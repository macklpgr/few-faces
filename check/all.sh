#!/bin/sh
# Runs every test and compares the output with output.txt. Takes about half a minute.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
{ c++ -O2 -std=c++17 -o "$T/edges" edges.cpp && "$T/edges" && python3 -B constants.py && python3 -B relations.py; } > "$T/out" || { cat "$T/out"; echo FAILED; exit 1; }
cat "$T/out"
cmp "$T/out" output.txt && echo "all tests passed, output as expected"
