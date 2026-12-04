import { createHash } from 'node:crypto'
import { mkdir, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { Script } from 'node:vm'
import { parseSync, types as t } from '@babel/core'
import type { VideoSpec } from './timeline.js'
import type { FilmVisualIssue } from './visual-review.js'
import {
  ResearchFilmDraftError,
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

function isAppExport(node: t.Node): boolean {
  if (!t.isMemberExpression(node) && !t.isOptionalMemberExpression(node)) return false
  const target = node.object
  if (!t.isMemberExpression(target) && !t.isOptionalMemberExpression(target)) return false
  if (
    t.isIdentifier(target.object) &&
    ['window', 'globalThis'].includes(target.object.name) &&
    memberName(target) === 'APP'
  )
    return true
  return isAppExport(target)
}

function validateAnimationCalls(
  code: string,
  input: ResearchVideoAnimationInput,
  scenes: VideoSpec['scenes']
): void {
  const ast = parseSync(code, { configFile: false, babelrc: false, sourceType: 'script' })
  if (!ast) throw new Error('Animation syntax tree is unavailable.')
  let appCall = false
  t.traverseFast(ast, (node) => {
    if (!t.isCallExpression(node) && !t.isOptionalCallExpression(node) && !t.isNewExpression(node))
      return
    if (isAppExport(node.callee)) appCall = true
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
    if (method !== 'cue') return
    const argument = node.arguments[0]
    const cue = t.isStringLiteral(argument)
      ? argument.value
      : t.isTemplateLiteral(argument) && !argument.expressions.length
        ? argument.quasis[0]?.value.cooked
        : undefined
    if (cue == null) return
    const match = cuePattern.exec(cue)
    if (!match || (match[1] === 'end' && match[2]))
      throw new ResearchFilmDraftError(
        `${input.path}: invalid cue ${JSON.stringify(cue)}. Use a caption line index, such as "0", or a scene end cue, such as "end-1".`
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
        `${input.path}: cue ${JSON.stringify(cue)} is missing from scene ${scene.id}, caption line ${index} (${JSON.stringify(caption ?? '')}). Use an actual caption token, the line index alone, or a numeric time.`
      )
    }
  })
  if (input.requiresSessionAppCall && !appCall)
    throw new ResearchFilmAppUsageError(
      `${input.path}: call a documented window.APP export in executable drawing code or in a shared helper used by this scene. Displaying the call as text does not render the approved App.`
    )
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
  onSyntaxError?: (failure: FilmAnimationSyntaxFailure, attempt: FilmValidationAttempt) => void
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
  await mkdir(join(directory, 'anims'), { recursive: false })
  const write = async (name: string): Promise<void> => {
    signal.throwIfAborted()
    const isShared = shared.includes(name)
    const required = panels
      .filter((panel) => panel.script === name)
      .flatMap((panel) => (Array.isArray(panel.use) ? (panel.use as string[]) : []))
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
      ...(name === scripts[0] &&
        'libs' in spec &&
        Array.isArray(spec.libs) &&
        spec.libs.includes('libs/app.js') && { requiresSessionAppCall: true })
    }
    const validate = (raw: string, attempt: FilmValidationAttempt): string => {
      const code = raw
        .trim()
        .replace(/^```(?:javascript|js|svg|html)?[ \t]*\r?\n([\s\S]*?)\r?\n```$/iu, '$1')
      if (!code) throw new Error('Animation source must not be empty.')
      const helpers = [...new Set(required)].map((p) => files[p]).join('\n;\n')
      const executable = `(function(k){${helpers}\n;\n${code}\n})`
      // Compile only. Model-generated code is never executed by the Node runtime.
      try {
        new Script(executable, { filename: name })
      } catch (error) {
        if (!(error instanceof SyntaxError)) throw error
        const markup = /^(?:```(?:svg|html)(?:\s|$)|<(?:svg\b|html\b|!doctype\b))/iu
        const failure: FilmAnimationSyntaxFailure = {
          animationFile: name,
          role: input.shared ? 'shared' : 'scene',
          completed,
          total,
          category:
            markup.test(raw.trimStart()) || markup.test(code.trimStart()) ? 'markup' : 'syntax',
          syntaxMessage: error.message
        }
        onSyntaxError?.(failure, attempt)
        throw new ResearchFilmAnimationSyntaxError(failure, error)
      }
      validateAnimationCalls(executable, input, scenes)
      return code
    }
    const key = createHash('sha256').update(JSON.stringify(input)).digest('hex')
    const reviewed = reviewedScripts?.get(name)
    const units =
      checkpoint && reviewed !== undefined
        ? {
            read: async () => reviewed,
            save: checkpoint.save
          }
        : checkpoint
    const code = await writeWithResearchFilmCorrection(
      (correction) => writer(input, signal, correction),
      validate,
      signal,
      units,
      key,
      visualIssues
        ?.filter((issue) => issue.script === name)
        .map((issue) => `Scene ${issue.scene}: ${issue.message}`)
        .join('\n')
    )
    signal.throwIfAborted()
    // A layout edit can change the cache key of an otherwise identical drawing.
    if (reviewed !== undefined && code === reviewed) await checkpoint?.save(key, code)
    await writeFile(join(directory, name), code, { flag: 'wx', mode: 0o600, signal })
    files[name] = code
    progress?.(++completed, total)
  }
  // Helpers can depend on earlier helpers; scene writers only receive the frozen helper set.
  for (const name of shared) await write(name)
  let next = 0
  let failure: unknown
  const lane = async (): Promise<void> => {
    try {
      for (let name = scripts[next++]; name && !signal.aborted; name = scripts[next++])
        await write(name)
    } catch (error) {
      failure ??= error
      controller.abort(error)
      throw error
    }
  }
  // Drain started requests before the presentation owner removes the job directory.
  const results = await Promise.allSettled(
    Array.from({ length: Math.min(2, scripts.length) }, lane)
  )
  if (results.some((result) => result.status === 'rejected')) throw failure
  signal.throwIfAborted()
}
