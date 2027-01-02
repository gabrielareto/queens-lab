#!/bin/bash
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
reject(){
    code=$1;shift
    got=0
    ./alpha "$@" >"$d/res" 2>"$d/err" || got=$?
    test "$code" = "$got" && test ! -s "$d/res" || exit 1
}
reject 1 1/0
reject 1 0/7
reject 1 1e-2x
reject 1 1e-12 --save data/seed.txt
reject 1 1e-24 --check /dev/null
reject 2 1e-170
reject 2 1e-106 --matrix-mib 1
reject 2 1e-80 --check data/seed.txt --threads 2
./alpha 1/1000 --threads 2 --save "$d/seed" >"$d/ok"
grep -q 'status=success' "$d/ok"
cmp data/seed.txt "$d/seed"
echo 'CLI verified: invalid requests, exhausted budgets, outward interval, saved witness.'
reject 1 1e-55 --solver invalid
reject 1 1e-55 --gmres-cap 0
reject 2 1e-55 --seed data/seed.txt --gmres-cap 1 --reserve-cap 1 --threads 2
grep -q 'test=gmres .*accepted=0' "$d/err"
grep -q 'test=richardson .*accepted=0' "$d/err"
./alpha 1e-55 --seed data/seed.txt --gmres-cap 1 --threads 2 >"$d/res" 2>"$d/err"
grep -q 'test=gmres .*accepted=0' "$d/err"
grep -q 'test=richardson .*accepted=1' "$d/err"
grep -q 'status=success' "$d/res"
echo 'Forced fallback and budget exhaustion passed.'
