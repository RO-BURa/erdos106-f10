#!/bin/sh
g++ -O3 -o strips strips.cpp
./strips 0 10.1 .12 .14 9
./strips 1 12.4 .13 .16 11
./strips 2 15 .14 .18 10
./strips 3 19 .16 .2 10
./strips 4 32 .2 .22 11
