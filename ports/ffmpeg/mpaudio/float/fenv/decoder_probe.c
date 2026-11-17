/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "controls.h"
#define main mpa_decode_packets
#include "../../adu/probe.c"
#undef main

int main(int argc, char **argv)
{
    mpa_test_controls(0, atoi(getenv("VIVE_TEST_ENV")));
    return mpa_decode_packets(argc, argv);
}
