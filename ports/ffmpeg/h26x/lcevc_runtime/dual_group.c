/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../tests/lcevc_groups.h"

static int publish(void *opaque, AVFrame *frame, int width, int height, AVRational tb)
{
    return frame ? test_lcevc_pixels(frame, width, height) : 0;
}

int main(int argc, char **argv)
{
    return test_lcevc_group(argv[1], 0, publish, NULL);
}
