/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../tests/parser_io.h"

int main(int argc, char **argv)
{
    if (argc != 3)
        return 1;
    return public_parser(!strcmp(argv[1], "h261") ? AV_CODEC_ID_H261 : AV_CODEC_ID_H263,
                         !strcmp(argv[2], "complete"));
}
