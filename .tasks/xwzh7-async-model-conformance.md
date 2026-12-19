---
status: todo
tags: [typescript, concurrency]
---
# Tie the tla-ts reservation model to the code

## Goal
`ts/src/reservations.tla.ts` is a hand-kept transcription of
`ts/src/reservations.ts`: nothing checks they agree, and a bug planted in
the code alone leaves the model green. Make CI catch that drift: replay
the model's behaviours (or a sample of them) against the real code under
fast-check's scheduler, with each model step mapped to one store call,
and compare the states. Measure what it costs and whether it catches a
change made to only one side.
