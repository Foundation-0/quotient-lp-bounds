#!/bin/sh
set -eu
cc -std=c11 -O3 -ffast-math -march=native -fPIC -shared search/contact.c -lm -o search/contact.so
