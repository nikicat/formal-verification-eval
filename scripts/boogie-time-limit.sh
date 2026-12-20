#!/bin/sh
# Boogie, as Gobra's Carbon backend runs it, with a time limit per goal.
# Carbon sets none, and Z3 cannot refute some nonlinear goals: without a
# limit, a planted bug such as go/demo's three-step Montgomery makes Gobra
# run forever; with one, Gobra reports a timeout (as an internal error,
# with no position). `make gobra-demo` mounts this into the container.
exec /boogie/Boogie /timeLimit:60 "$@"
