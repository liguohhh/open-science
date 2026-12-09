import { createLogger } from '@aipoch/diagnostics/node'
import type { FilmHtmlCheckRequest } from '../desktop-native-contract'

const log = createLogger('research-video')

export const FILM_REVIEW_PHASES = [
  'render-queue',
  'read-html',
  'prepare-session',
  'load-url',
  'player-ready',
  'visual-check',
  'capture-frames'
] as const

type FilmReviewPhase = (typeof FILM_REVIEW_PHASES)[number]

export type FilmReviewStep = <T>(phase: FilmReviewPhase, work: () => Promise<T>) => Promise<T>

export function createFilmReviewTiming(
  requestId: string,
  aspect: '16x9' | '9x16',
  attemptContext: FilmHtmlCheckRequest['attemptContext']
): {
  step: FilmReviewStep
  recordRetry: () => void
  rendererGone: (details: Electron.RenderProcessGoneDetails) => void
  report: (outcome: 'completed' | 'failed' | 'timeout' | 'cancelled') => void
} {
  const started = performance.now()
  const stagesMs: Partial<Record<FilmReviewPhase, number>> = {}
  let phase: FilmReviewPhase = 'render-queue'
  let retryCount = 0
  let rendererExit: Pick<Electron.RenderProcessGoneDetails, 'reason' | 'exitCode'> | undefined
  return {
    async step(nextPhase, work) {
      phase = nextPhase
      const began = performance.now()
      try {
        return await work()
      } finally {
        stagesMs[nextPhase] = (stagesMs[nextPhase] ?? 0) + Math.round(performance.now() - began)
      }
    },
    recordRetry() {
      retryCount++
    },
    rendererGone({ reason, exitCode }) {
      rendererExit = { reason, exitCode }
    },
    report(outcome) {
      const fields = {
        ...attemptContext,
        requestId,
        aspect,
        phase,
        outcome,
        retryCount,
        durationMs: Math.round(performance.now() - started),
        stagesMs,
        ...rendererExit
      }
      if (outcome === 'failed' || outcome === 'timeout') log.warn('film review timing', fields)
      else log.info('film review timing', fields)
    }
  }
}
