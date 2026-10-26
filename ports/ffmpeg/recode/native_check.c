/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "encode/native.h"
#include "media_io.h"
#include "transcode/host.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

bool vr_input_open(uint64_t *input);
bool vr_input_close(uint64_t input);
bool vr_encoder_open(uint64_t input, uint64_t index, uint64_t *encoder);
bool ve_encoder_close(uint64_t encoder);
bool vt_input_open(uint64_t *input);
bool vt_input_close(uint64_t input);
bool vt_input_streams(uint64_t input, uint64_t *count);
bool ve_output_new(uint64_t *output);
bool ve_header(uint64_t encoder, uint64_t output);
bool ve_trailer(uint64_t output);
bool ve_output_close(uint64_t output);

static const uint64_t sentinel = UINT64_C(0x49aa14f1703de55e);
static const char *mode, *source, *destination, *replacement;

static bool check_index(uint64_t input)
{
    uint64_t count, encoder = sentinel;
    if (!vt_input_streams(input, &count)) return false;
    uint64_t index = !strcmp(mode,"max") ? UINT64_MAX : count;
    if (vr_encoder_open(input, index, &encoder)) {
        ve_encoder_close(encoder);
        return false;
    }
    printf("streams=%" PRIu64 " rejected=%" PRIu64 " out=%016" PRIx64 "\n", count, index, encoder);
    return encoder == sentinel;
}

static bool refused_output(struct ViveMediaInput *owner, const char *path, int error)
{
    int fd = vive_open_media_output(source, path, true, owner);
    if (fd < 0) return errno == error;
    close(fd);
    return false;
}

static bool check_order(uint64_t input)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input, *duplicate = NULL;
    struct ViveMediaInput *owner = ctx->opaque, vacant = {0};
    struct ViveFileIdentity *opened = owner->opened;
    unsigned count = owner->count;
    uint64_t second = sentinel;
    if (!count || !refused_output(&vacant, destination, EBUSY) ||
        vive_open_media_input(&duplicate, owner, source, NULL) != AVERROR(EBUSY) || duplicate ||
        vr_input_open(&second) || second != sentinel || owner->active != ctx ||
        owner->opened != opened || owner->count != count || !refused_output(owner, source, EINVAL))
        return false;

    int fd = vive_open_media_output(source, destination, true, owner);
    if (fd < 0) return false;
    bool kept = write(fd, "held", 4) == 4;
    struct ViveFileIdentity admitted = owner->output;
    if (close(fd) || !kept || !refused_output(owner, destination, EBUSY) ||
        owner->output.device != admitted.device || owner->output.inode != admitted.inode ||
        !vt_input_close(input) || owner->active || !owner->output_open ||
        !refused_output(owner, destination, EBUSY) || vr_input_open(&second) || second != sentinel)
        return false;
    return true;
}

static bool check_retained_encoder(uint64_t input)
{
    uint64_t streams, encoder, output, next = sentinel;
    if (!vt_input_streams(input, &streams) || !streams || !vr_encoder_open(input, 0, &encoder))
        return false;
    bool ok = vr_input_close(input) && !rename(replacement, source) &&
              !vr_input_open(&next) && next == sentinel;
    if (ve_output_new(&output)) {
        if (ve_header(encoder, output)) {
            ve_trailer(output);
            ok = false;
        }
        if (!ve_output_close(output)) ok = false;
    } else {
        ok = false;
    }
    if (!ve_encoder_close(encoder)) return false;
    return ok;
}

static bool checked_job(uint64_t limit, uint64_t *frames, uint64_t *packets)
{
    uint64_t input = sentinel;
    if (!strcmp(mode,"retry") && (vr_input_open(&input) || input != sentinel || rename(replacement, source)))
        return false;
    if (!vr_input_open(&input)) return false;
    bool ok;
    if (!strcmp(mode,"order")) {
        ok = check_order(input);
    } else if (!strcmp(mode,"retained")) {
        ok = check_retained_encoder(input);
    } else if (!strcmp(mode,"reset") || !strcmp(mode,"retry")) {
        ok = vr_input_close(input);
    } else {
        ok = check_index(input);
        if (!vr_input_close(input)) return false;
    }
    *frames = *packets = 0;
    return ok;
}

/* Enter the real raw decoder command context to exercise its constructor with
   the recode closer. The separate complete CLI exercises the checked scheduler. */
bool vive_transcode(uint64_t pixfmt, uint64_t limit, uint64_t *frames)
{
    uint64_t input;
    if (!vt_input_open(&input)) return false;
    struct ViveMediaInput *owner = ((AVFormatContext *)(uintptr_t)input)->opaque;
    if (!owner->count || !vr_input_close(input) || owner->active || owner->opened || owner->count ||
        !owner->input_claimed)
        return false;
    *frames = 0;
    return true;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    mode = argv[1]; source = argv[2]; destination = argv[3];
    replacement = argv[4];
    if (!strcmp(mode,"reverse")) return vt_run_command(source, destination, true, 1, 0);
    if (!strcmp(mode,"reset") && ve_run_job(source, destination, true, true, 1, UINT64_MAX, checked_job, "first command failed"))
        return 1;
    return ve_run_job(source, destination, true, true, 1, UINT64_MAX, checked_job, "host input check failed");
}
