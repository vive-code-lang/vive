/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "command.h"
#include "client.h"
#include "command_args.h"
#include "../media.h"
#include <errno.h>
#include <string.h>
#include <libavutil/error.h>
#include <libavutil/log.h>

bool mpa_command_requested(int argc, char **argv)
{
    return mpa_input_requested(argc, argv);
}

static int write_audio(struct MpaClient *client, FILE *input, const struct MpaCommandArgs *opts)
{
    struct MpaFrame first;
    int ret = mpa_client_next(client, &first);
    if (ret < 0) return ret;

    FILE *output = open_output(input, opts->output, opts->overwrite);
    if (!output) {
        int error = AVERROR(errno);
        if (ret > 0) mpa_client_frame_release(&first);
        return error;
    }
    if (ret > 0) {
        ret = mpa_client_frame_write(&first, output);
        if (ret >= 0) ret = mpa_client_write(client, output);
    }
    if (output != stdout && fclose(output) && ret >= 0) ret = AVERROR(errno);
    return ret;
}

int mpa_command(int argc, char **argv)
{
    struct MpaCommandArgs opts;
    if (!mpa_command_args(argc, argv, &opts)) {
        fputs("usage: vive-ffmpeg [-y] [-c:a mp3|mp3float] -f mp3 -i INPUT -f s16le|f32le OUTPUT\n", stderr);
        return 2;
    }
    static const int levels[] = {AV_LOG_QUIET, AV_LOG_ERROR, AV_LOG_INFO};
    av_log_set_level(levels[opts.log]);
    FILE *input = !strcmp(opts.input, "-") ? stdin : fopen(opts.input, "rb");
    if (!input) {
        if (opts.log >= MPA_ERROR) perror(opts.input);
        return 1;
    }
    struct MpaClient *client = NULL;
    int ret = mpa_client_open(&client, input, input != stdin, opts.decoder, opts.format);
    if (ret >= 0) {
        if (opts.log >= MPA_INFO)
            fprintf(stderr, "mp3: %s (%s), libavformat presentation\n", mpa_client_route(client), mpa_client_decoder(client));
        ret = write_audio(client, input, &opts);
    }
    mpa_client_close(&client);
    if (input != stdin && fclose(input) && ret >= 0) ret = AVERROR(errno);
    if (ret < 0 && opts.log >= MPA_ERROR) fprintf(stderr, "mp3: %s\n", av_err2str(ret));
    return ret < 0;
}
