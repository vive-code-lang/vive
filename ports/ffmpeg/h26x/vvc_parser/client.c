/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../tests/parser_io.h"

int main(int argc, char **argv)
{
    if (argc != 2)
        return 1;
    av_log_set_level(AV_LOG_QUIET);
    return public_parser(AV_CODEC_ID_VVC, !strcmp(argv[1], "complete"));
}
