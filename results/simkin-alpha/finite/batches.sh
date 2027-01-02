#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LC_ALL=C
printf '%s\0' LogBatch/B*.lean | xargs -0 -P "${JOBS:-1}" -n 1 bash -c '
file="$1"
if ! lean -j1 -o "${file%.lean}.olean" "$file" >"${file%.lean}.log" 2>&1; then
 head -7 "${file%.lean}.log"|cut -c1-160
 exit 255
fi
echo "Checked $file"
' log-job
