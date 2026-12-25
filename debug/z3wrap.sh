#!/bin/sh
# Throwaway: run Z3, and on an abnormal exit log its status and stderr.
err=$(mktemp)
/usr/bin/z3 "$@" 2>"$err"
s=$?
if [ $s -ne 0 ] || [ -n "$Z3_LOG_ALL" ]; then
  { echo "Z3DEATH pid=$$ status=$s $(date +%T)"; tail -5 "$err" | sed 's/^/Z3ERR /'; } >> /work/z3deaths.log
fi
rm -f "$err"; exit $s
