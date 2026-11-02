/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/cpu.h"
#define main vp6_registered_main
#include "../vp6/registered.c"
#undef main

int main(int argc, char **argv)
{
    av_force_cpu_flags(0);
    return vp6_registered_main(argc, argv);
}
