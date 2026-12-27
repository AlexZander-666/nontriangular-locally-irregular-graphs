#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798355520 FORCE_SOURCE_DATE=1 TZ=UTC TMPDIR="$PWD"
test -s main.tex && test -s disclosure.pdf || exit 1
tmp=$(mktemp -d "$PWD/typeset.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
cp main.tex disclosure.pdf "$tmp/"
(
    cd "$tmp"
    for pass in 1 2
    do
        pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
    done
    test -s main.pdf
    cmp -s main.pdf ../main.pdf || mv main.pdf ../main.pdf
)
