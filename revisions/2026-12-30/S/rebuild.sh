#!/bin/bash
set -euo pipefail
umask 077
S=$(cd "$(dirname "$0")" && pwd -P)
out=$(realpath -m "${1:?new output path}")
pkg=$(realpath -e "${2:?external package directory}")
bin=$(realpath -e "${3:?toolchain bin directory}")
[[ "$out/" != "$S/"* && "$out/" != "$pkg/"* ]]
cd "$S"
sha256sum -c --quiet SHA256SUMS
mkdir "$out"
mkdir "$out"/{tmp,cache,home}
env -i HOME="$out/home" PATH="$bin:/usr/bin:/bin" GIT_OPTIONAL_LOCKS=0 LANG=C.UTF-8 TMPDIR="$out/tmp" LAKE_CACHE_DIR="$out/cache" LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 /usr/bin/time -v -o "$out/time.log" nice -n 12 /usr/bin/python3 -IB verify.py "$out" "$pkg" >"$out/build.log" 2>&1
sha256sum -c --quiet SHA256SUMS
cat "$out/run.json"
