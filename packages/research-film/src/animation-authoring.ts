import { createHash } from 'node:crypto'
import { mkdir, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { Script } from 'node:vm'
import { parseSync, traverse, types as t, type NodePath } from '@babel/core'
import type { VideoSpec } from './timeline.js'
import type { FilmVisualIssue } from './visual-review.js'
import {
  ResearchFilmDraftError,
  ResearchFilmIncompleteError,
  writeWithResearchFilmCorrection,
  type FilmAuthoringCheckpoint,
  type FilmValidationAttempt
} from './authoring-correction.js'

export type ResearchVideoAnimationInput = {
  path: string
  shared: boolean
  spec: VideoSpec
  sharedFiles: Record<string, string>
  requiresSessionAppCall?: boolean
}
export type ResearchVideoAnimationWriter = (
  input: ResearchVideoAnimationInput,
  signal: AbortSignal,
  correction?: { draft: string; error: string }
) => Promise<string>

export type FilmAnimationSyntaxFailure = Readonly<{
  animationFile: string
  role: 'shared' | 'scene'
  completed: number
  total: number
  category: 'markup' | 'syntax'
  syntaxMessage: string
}>

export class ResearchFilmAnimationSyntaxError extends ResearchFilmDraftError {
  constructor(
    readonly failure: FilmAnimationSyntaxFailure,
    cause: SyntaxError
  ) {
    const { animationFile, role, completed, total, category, syntaxMessage } = failure
    const description =
      role === 'shared' ? 'shared drawing functions' : 'scene execution statements'
    const format =
      category === 'markup'
        ? 'The draft is raw SVG or HTML markup. Rewrite it as JavaScript. Use JavaScript to add markup with k.dom.'
        : 'Return a complete, syntactically valid JavaScript file.'
    super(
      `Could not compile ${animationFile} (${description}, ${completed}/${total} completed). ${format} ${syntaxMessage}`,
      { cause }
    )
  }
}

export class ResearchFilmAppUsageError extends ResearchFilmDraftError {}

const cuePattern = /^(end|\d+)(\.end|:([^\s+-]+(?:-[^\s+\d-][^\s+-]*)*))?([+-]\d+(?:\.\d+)?)?$/u
const cueWord = (text: string): string => text.toLowerCase().replace(/[^\p{L}\p{N}_.%,]/gu, '')

function memberName(node: t.MemberExpression | t.OptionalMemberExpression): string | undefined {
  if (node.computed) return t.isStringLiteral(node.property) ? node.property.value : undefined
  return t.isIdentifier(node.property) ? node.property.name : undefined
}

type SessionAppReference = 'browser' | 'app' | 'export'
type AnimationPath = NodePath<t.Node | null | undefined>

function referencesSessionApp(
  path: AnimationPath | AnimationPath[],
  kind: SessionAppReference,
  seen: ReadonlySet<t.Node> = new Set()
): boolean {
  if (Array.isArray(path) || !path.node || seen.has(path.node) || seen.size >= 24) return false
  const next = new Set(seen).add(path.node)
  const follow = (child: AnimationPath | AnimationPath[], target = kind): boolean =>
    referencesSessionApp(child, target, next)
  if (path.isIdentifier()) {
    const binding = path.scope.getBinding(path.node.name)
    if (!binding) return kind === 'browser' && ['window', 'globalThis'].includes(path.node.name)
    if (!binding.constant || !binding.path.isVariableDeclarator()) return false
    const init = binding.path.get('init')
    return binding.path.get('id').isObjectPattern()
      ? kind === 'export' && follow(init, 'app')
      : follow(init)
  }
  if (path.isMemberExpression() || path.isOptionalMemberExpression()) {
    if (kind === 'export') return follow(path.get('object'), 'app') || follow(path.get('object'))
    return (
      kind === 'app' && memberName(path.node) === 'APP' && follow(path.get('object'), 'browser')
    )
  }
  if (path.isConditionalExpression())
    return follow(path.get('consequent')) || follow(path.get('alternate'))
  if (path.isLogicalExpression()) return follow(path.get('left')) || follow(path.get('right'))
  if (!path.isCallExpression() && !path.isOptionalCallExpression()) return false
  const callee = path.get('callee')
  if (Array.isArray(callee) || !callee.isIdentifier()) return false
  const binding = callee.scope.getBinding(callee.node.name)
  if (!binding?.constant) return false
  const helper = binding.path.isVariableDeclarator() ? binding.path.get('init') : binding.path
  if (!helper.isFunction()) return false
  const body = helper.get('body')
  if (Array.isArray(body) || !body.isBlockStatement()) return follow(body)
  let found = false
  body.traverse({
    Function(nested) {
      nested.skip()
    },
    ReturnStatement(returned) {
      if (!follow(returned.get('argument'))) return
      found = true
      returned.stop()
    }
  })
  return found
}

function hasSessionAppCall(ast: t.File): boolean {
  let found = false
  traverse(ast, {
    enter(path) {
      if (!path.isCallExpression() && !path.isOptionalCallExpression() && !path.isNewExpression())
        return
      if (!referencesSessionApp(path.get('callee'), 'export')) return
      found = true
      path.stop()
    }
  })
  return found
}

const animationBrowserCalls = new Set([
  'addEventListener',
  'alert',
  'atob',
  'btoa',
  'cancelAnimationFrame',
  'cancelIdleCallback',
  'clearInterval',
  'clearTimeout',
  'confirm',
  'createImageBitmap',
  'dispatchEvent',
  'fetch',
  'getComputedStyle',
  'matchMedia',
  'postMessage',
  'prompt',
  'queueMicrotask',
  'removeEventListener',
  'requestAnimationFrame',
  'requestIdleCallback',
  'scrollBy',
  'scrollTo',
  'setInterval',
  'setTimeout',
  'structuredClone'
])

function validateHelperCalls(ast: t.File, file: string, helperEnd: number): void {
  const check = (path: NodePath<t.CallExpression | t.OptionalCallExpression>): void => {
    const { callee } = path.node
    if (!t.isIdentifier(callee)) return
    const { name } = callee
    if (path.scope.hasBinding(name) || animationBrowserCalls.has(name)) return
    const helpers = Object.entries(path.scope.getAllBindings())
      .filter(([, binding]) => {
        const definition = binding.path
        return (
          (definition.node.start ?? helperEnd) < helperEnd &&
          (definition.isFunctionDeclaration() ||
            (definition.isVariableDeclarator() && definition.get('init').isFunction()))
        )
      })
      .map(([name]) => name)
      .sort()
    throw new ResearchFilmDraftError(
      `${file}: ${name} is not defined. Available shared functions: ${helpers.join(', ') || 'none'}. Call a supplied helper or define the function locally.`
    )
  }
  traverse(ast, { CallExpression: check, OptionalCallExpression: check })
}

function animationVisualFeedback(
  issues: FilmVisualIssue[] | undefined,
  script: string
): string | undefined {
  const findings = issues?.filter((issue) => issue.script === script) ?? []
  if (!findings.length) return undefined
  const distinct = new Map<string, string>()
  for (const issue of [
    ...findings.filter((issue) => issue.renderFailure),
    ...findings.filter((issue) => !issue.renderFailure)
  ]) {
    const key =
      issue.scene +
      ':' +
      issue.message
        .replace(/^(?:9x16|16x9): /u, '')
        .replace(/ at \d+(?:\.\d+)?s into the scene/gu, '')
    if (!distinct.has(key)) distinct.set(key, `Scene ${issue.scene}: ${issue.message}`)
    if (distinct.size === 6) break
  }
  return [
    'Fix the listed findings only. Preserve the existing drawing and timing elsewhere. Check both aspect ratios and return concise executable JavaScript only.',
    ...distinct.values()
  ].join('\n')
}

function validateLiteralCue(
  argument: t.Node | null | undefined,
  scenes: VideoSpec['scenes'],
  file: string
): void {
  const cue = t.isStringLiteral(argument)
    ? argument.value
    : t.isTemplateLiteral(argument) && !argument.expressions.length
      ? argument.quasis[0]?.value.cooked
      : undefined
  if (cue == null) return
  const match = cuePattern.exec(cue)
  if (!match || (match[1] === 'end' && match[2]))
    throw new ResearchFilmDraftError(
      `${file}: invalid cue ${JSON.stringify(cue)}. Use a caption line index, such as "0", or a scene end cue, such as "end-1".`
    )
  if (match[1] === 'end') return
  const index = Number(match[1])
  for (const scene of scenes) {
    const caption = scene.lines[index]?.caption
    const keyword = match[3] && cueWord(match[3])
    if (
      caption !== undefined &&
      (!match[3] ||
        (keyword &&
          caption
            .trim()
            .split(/\s+/u)
            .some((word) => cueWord(word).startsWith(keyword))))
    )
      continue
    throw new ResearchFilmDraftError(
      `${file}: cue ${JSON.stringify(cue)} is missing from scene ${scene.id}, caption line ${index} (${JSON.stringify(caption ?? '')}). Use an actual caption token, the line index alone, or a numeric time.`
    )
  }
}

function validateAnimationCalls(
  code: string,
  input: ResearchVideoAnimationInput,
  scenes: VideoSpec['scenes'],
  helperEnd: number
): boolean {
  const ast = parseSync(code, { configFile: false, babelrc: false, sourceType: 'script' })
  if (!ast) throw new Error('Animation syntax tree is unavailable.')
  validateHelperCalls(ast, input.path, helperEnd)
  t.traverseFast(ast, (node) => {
    if (!t.isCallExpression(node) && !t.isOptionalCallExpression(node) && !t.isNewExpression(node))
      return
    const callee = node.callee
    if (
      (!t.isMemberExpression(callee) && !t.isOptionalMemberExpression(callee)) ||
      !t.isIdentifier(callee.object, { name: 'k' })
    )
      return
    const method = memberName(callee)
    if (
      (method === 'camera' || method === 'group') &&
      node.arguments.length < 2 &&
      !node.arguments.some((argument) => t.isSpreadElement(argument))
    )
      throw new ResearchFilmDraftError(
        `${input.path}: k.${method}(options, draw) needs a drawing function as its second argument. Move the intended drawing statements into the callback or remove the call.`
      )
    const check = (argument: t.Node | null | undefined): void =>
      validateLiteralCue(argument, scenes, input.path)
    if (method === 'cue' || method === 'since' || method === 'seg') check(node.arguments[0])
    if (method === 'seg' && !t.isSpreadElement(node.arguments[0])) check(node.arguments[1])
    if (method === 'timeline' && t.isArrayExpression(node.arguments[0])) {
      for (const key of node.arguments[0].elements)
        if (t.isArrayExpression(key)) check(key.elements[0])
    }
  })
  // Check assignments and local helper returns as well as direct calls. The visual
  // review verifies that the App runs, since static inspection cannot prove which scene draws it.
  const appCall =
    'libs' in input.spec &&
    Array.isArray(input.spec.libs) &&
    input.spec.libs.includes('libs/app.js') &&
    hasSessionAppCall(ast)
  if (input.requiresSessionAppCall && !appCall)
    throw new ResearchFilmAppUsageError(
      `${input.path}: call a documented window.APP export in executable drawing code or in a shared helper used by this scene. Displaying the call as text does not render the approved App.`
    )
  return appCall
}

/** Validate before authoring so an invalid plan can use the screenplay's correction allowance. */
export function researchVideoAnimationPlan(spec: VideoSpec): {
  panels: VideoSpec['scenes'][number]['panels']
  shared: string[]
  scripts: string[]
} {
  const panels = spec.scenes.flatMap((scene) => scene.panels).filter((p) => p.type === 'animation')
  const path = (value: unknown): string => {
    if (typeof value !== 'string' || !/^anims\/[a-zA-Z0-9][\w-]{0,100}\.js$/.test(value))
      throw new Error('Animation files must use anims/<name>.js')
    return value
  }
  const shared = [...new Set(panels.flatMap((p) => (Array.isArray(p.use) ? p.use : []).map(path)))]
  const scripts = [...new Set(panels.map((p) => path(p.script)))]
  const paths = [...shared, ...scripts]
  if (paths.length > 16 || new Set(paths.map((p) => p.toLowerCase())).size !== paths.length)
    throw new Error(
      'Use at most 16 distinct animation files; shared helpers and scene scripts must have separate names.'
    )
  return { panels, shared, scripts }
}

function withoutLeadingThinking(raw: string): string {
  let text = raw.trim()
  while (text.startsWith('<think>')) {
    const end = text.indexOf('</think>', 7)
    if (end < 0) break
    text = text.slice(end + 8).trimStart()
  }
  return text
}

// Only an unambiguous complete fence can replace a rejected response.
function animationFence(
  text: string
): { language: string; body: string; whole: boolean } | undefined {
  const markers = text.matchAll(/^[ \t]*```([a-z]*)[ \t]*\r?$/gimu)
  const open = markers.next().value
  const close = markers.next().value
  if (!open || !close || close[1] || !markers.next().done) return undefined
  return {
    language: open[1].toLowerCase(),
    body: text.slice(open.index + open[0].length, close.index).trim(),
    whole: open.index === 0 && close.index + close[0].length === text.length
  }
}

function animationSyntaxError(source: string, file: string): SyntaxError | undefined {
  try {
    // Compile only. Model-generated code is never executed by the Node runtime.
    new Script(source, { filename: file })
    return undefined
  } catch (error) {
    if (!(error instanceof SyntaxError)) throw error
    return error
  }
}

// Keep only punctuation around V8's caret. Words, identifiers and numbers stay private.
function rejectedSyntaxContext(error: SyntaxError): string | undefined {
  const [, line, caret] = (error.stack ?? '').split('\n', 3)
  const column = caret?.indexOf('^') ?? -1
  if (column < 0 || !line) return undefined
  return line
    .slice(Math.max(0, column - 50), column + 70)
    .replace(/[^()[\]{}<>.,:=;+*/?!&|'"` -]+/gu, '…')
}

/** Original skill format: local shared helpers (`use`) followed by per-scene draw(k) bodies. */
export async function writeResearchVideoAnimations(
  spec: VideoSpec,
  directory: string,
  writer: ResearchVideoAnimationWriter | undefined,
  parentSignal: AbortSignal,
  checkpoint?: FilmAuthoringCheckpoint,
  progress?: (completed: number, total: number) => void,
  visualIssues?: FilmVisualIssue[],
  reviewedScripts?: ReadonlyMap<string, string>,
  onSyntaxError?: (
    failure: FilmAnimationSyntaxFailure,
    attempt: FilmValidationAttempt,
    syntaxContext?: string
  ) => void,
  onRepairFallback?: (file: string, category: string) => void
): Promise<void> {
  const { panels, shared, scripts } = researchVideoAnimationPlan(spec)
  const total = shared.length + scripts.length
  let completed = 0
  progress?.(completed, total)
  if (!panels.length) return
  if (!writer) throw new Error('Animation authoring is unavailable.')
  const controller = new AbortController()
  const signal = AbortSignal.any([parentSignal, controller.signal])
  const files: Record<string, string> = {}
  const sessionAppScript =
    'libs' in spec && Array.isArray(spec.libs) && spec.libs.includes('libs/app.js')
      ? scripts[0]
      : undefined
  let hasSessionAppCall = false
  await mkdir(join(directory, 'anims'), { recursive: false })
  const write = async (name: string, requiresSessionAppCall = false): Promise<void> => {
    signal.throwIfAborted()
    const isShared = shared.includes(name)
    const required = panels.flatMap((panel) => {
      const helpers = Array.isArray(panel.use) ? (panel.use as string[]) : []
      if (panel.script === name) return helpers
      return isShared && helpers.includes(name) ? helpers.filter((helper) => files[helper]) : []
    })
    const scenes = spec.scenes.filter((scene) =>
      scene.panels.some(
        (panel) =>
          panel.script === name ||
          (isShared && Array.isArray(panel.use) && panel.use.includes(name))
      )
    )
    const input: ResearchVideoAnimationInput = {
      path: name,
      shared: isShared,
      spec,
      sharedFiles: Object.fromEntries(shared.filter((p) => files[p]).map((p) => [p, files[p]])),
      ...(requiresSessionAppCall && { requiresSessionAppCall })
    }
    let appCall = false
    const validate = (raw: string, attempt: FilmValidationAttempt): string => {
      const text = withoutLeadingThinking(raw)
      const fence = animationFence(text)
      const js = fence?.language === 'js' || fence?.language === 'javascript'
      const markupFence =
        fence?.language === 'html' || fence?.language === 'svg' || fence?.language === 'xml'
      let code = fence?.whole && (js || markupFence || !fence.language) ? fence.body : text
      const helpers = [...new Set(required)].map((p) => files[p]).join('\n;\n')
      const prefix = '(function(k){' + helpers + '\n;\n'
      const wrap = (body: string): string => prefix + body + '\n})'
      let executable = wrap(code)
      let error = animationSyntaxError(executable, name)
      if (error && js && fence && !fence.whole) {
        code = fence.body
        executable = wrap(code)
        error = animationSyntaxError(executable, name)
      }
      if (!code) throw new ResearchFilmDraftError('Animation source must not be empty.')
      if (error) {
        const markup = /^(?:```(?:svg|xml|html)(?:\s|$)|<(?:[!?][a-z]|[a-z][\w.:-]*\b))/iu
        const failure: FilmAnimationSyntaxFailure = {
          animationFile: name,
          role: input.shared ? 'shared' : 'scene',
          completed,
          total,
          category: markupFence || markup.test(code.trimStart()) ? 'markup' : 'syntax',
          syntaxMessage: error.message
        }
        onSyntaxError?.(failure, attempt, rejectedSyntaxContext(error))
        throw new ResearchFilmAnimationSyntaxError(failure, error)
      }
      appCall = validateAnimationCalls(executable, input, scenes, prefix.length)
      return code
    }
    const key = createHash('sha256').update(JSON.stringify(input)).digest('hex')
    const reviewed = reviewedScripts?.get(name)
    const units =
      checkpoint && reviewed !== undefined
        ? {
            read: async (lookup: string) => (lookup === key ? reviewed : checkpoint.read(lookup)),
            save: checkpoint.save
          }
        : checkpoint
    const feedback = animationVisualFeedback(visualIssues, name)
    const code = await writeWithResearchFilmCorrection(
      (correction) => writer(input, signal, correction).then(withoutLeadingThinking),
      validate,
      signal,
      units,
      key,
      feedback,
      (parsed) => parsed,
      true,
      feedback &&
        reviewed !== undefined &&
        !visualIssues?.some((issue) => issue.script === name && (issue.renderFailure || issue.app))
        ? (error) => {
            const retained = validate(reviewed, 'checkpoint')
            onRepairFallback?.(
              name,
              error instanceof ResearchFilmAnimationSyntaxError
                ? error.failure.category
                : error instanceof ResearchFilmIncompleteError
                  ? 'incomplete'
                  : 'validation'
            )
            return retained
          }
        : undefined
    )
    signal.throwIfAborted()
    // A layout edit can change the cache key of an otherwise identical drawing.
    if (!feedback && reviewed !== undefined && code === reviewed) await checkpoint?.save(key, code)
    await writeFile(join(directory, name), code, { flag: 'wx', mode: 0o600, signal })
    files[name] = code
    if (!isShared && appCall) hasSessionAppCall = true
    progress?.(++completed, total)
  }
  // Helpers can depend on earlier helpers; scene writers only receive the frozen helper set.
  for (const name of shared) await write(name)
  // Any scene can render the approved App. If the other scenes do not call it, use
  // the opening illustration to introduce it. Playback still verifies actual use.
  const concurrentScripts = sessionAppScript ? scripts.slice(1) : scripts
  let next = 0
  let failure: unknown
  const lane = async (): Promise<void> => {
    try {
      for (
        let name = concurrentScripts[next++];
        name && !signal.aborted;
        name = concurrentScripts[next++]
      )
        await write(name)
    } catch (error) {
      failure ??= error
      controller.abort(error)
      throw error
    }
  }
  // Drain started requests before the presentation owner removes the job directory.
  const results = await Promise.allSettled(
    Array.from({ length: Math.min(2, concurrentScripts.length) }, lane)
  )
  if (results.some((result) => result.status === 'rejected')) throw failure
  signal.throwIfAborted()
  if (sessionAppScript) await write(sessionAppScript, !hasSessionAppCall)
}
