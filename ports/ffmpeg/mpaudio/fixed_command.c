/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "fixed_command.h"
#include "command_args.h"
#include "fixed.h"
#include "../media.h"
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static bool fixed_args(int argc, char **argv, struct MpaCommandArgs *o)
{
    return mpa_command_args(argc, argv, o) && o->decoder == MPA_FIXED && o->format == MPA_S16LE;
}

bool mpa_fixed_command_requested(int argc, char **argv)
{
    struct MpaCommandArgs o;
    return fixed_args(argc, argv, &o);
}

static bool write_audio(FILE *input, const struct MpaCommandArgs *o)
{
    struct stat st;
    if (fstat(fileno(input), &st)) {
        if (o->log >= MPA_ERROR) perror(o->input);
        return false;
    }
    bool known = input != stdin && S_ISREG(st.st_mode);
    struct Mp3FixedReader reader;
    mp3_fixed_init(&reader, input, known, known ? (uint64_t)st.st_size : 0);
    struct Mp3Pcm first;
    /* An entirely trimmed stream still needs the MP3 demuxer's two audio headers. */
    if (!mp3_fixed_next(&reader, &first) || (!first.data && reader.trimmed_packets < 2)) {
        if (o->log >= MPA_ERROR) fputs("mp3: no supported fixed Layer III frame\n", stderr);
        return false;
    }
    if (o->log >= MPA_INFO) fputs("mp3: standalone-checked (mp3), Vive fixed S16LE\n", stderr);
    FILE *output = open_output(input, o->output, o->overwrite);
    if (!output) {
        if (o->log >= MPA_ERROR) perror(o->output);
        return false;
    }
    bool ok = mp3_fixed_write(&reader, &first, output);
    if (output != stdout && fclose(output)) ok = false;
    if (!ok && o->log >= MPA_ERROR) fputs("mp3: fixed decode or output failed\n", stderr);
    return ok;
}

int mpa_fixed_command(int argc, char **argv)
{
    struct MpaCommandArgs o;
    if (!fixed_args(argc, argv, &o)) return 2;
    FILE *input = !strcmp(o.input, "-") ? stdin : fopen(o.input, "rb");
    if (!input) {
        if (o.log >= MPA_ERROR) perror(o.input);
        return 1;
    }
    bool ok = write_audio(input, &o);
    if (input != stdin && fclose(input)) ok = false;
    return !ok;
}
