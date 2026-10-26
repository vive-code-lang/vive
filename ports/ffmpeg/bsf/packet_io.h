/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "bsf_vive.h"

#ifdef VIVE_BSF_CUSTODY_TESTS
#include <stdio.h>
#include <stdlib.h>
#define BSF_EVENT(name, code) do { if (getenv("VIVE_BSF_TRACE")) fprintf(stderr, "VIVE_BSF %s %d\n", name, code); } while (0)
#else
#define BSF_EVENT(name, code) ((void)0)
#endif

struct ViveBsfCall {
    AVBSFContext *ctx;
    AVPacket *input, *output;
    bool claimed;
};

static _Thread_local struct ViveBsfCall *vive_bsf_current;

int ff_vive_bsf_run(AVBSFContext *ctx, AVPacket *input, AVPacket *output, unsigned all,
                    bool (*filter)(uint64_t, uint64_t *))
{
    struct ViveBsfCall *previous = vive_bsf_current;
    struct ViveBsfCall call = { ctx, input, output, false };
    uint64_t status;
    vive_bsf_current = &call;
    bool returned = filter(all, &status);
    vive_bsf_current = previous;
    return returned ? -(int64_t)status : AVERROR_INVALIDDATA;
}

static bool vbsf_result(int ret, uint64_t *why)
{
    if (ret >= 0)
        return true;
    *why = -(int64_t)ret;
    return false;
}

/* Only a registered invocation can issue a handle, once. No host address is an entry argument. */
bool vbsf_receive(uint64_t kind, uint64_t *handle, uint64_t *why)
{
    struct ViveBsfCall *call = vive_bsf_current;
    if (!call || call->claimed || ((kind == 0) != (call->input == call->output)))
        return vbsf_result(AVERROR(EINVAL), why);
    call->claimed = true;
    int ret = ff_bsf_get_packet_ref(call->ctx, call->input);
    BSF_EVENT("receive", ret);
    if (!vbsf_result(ret, why))
        return false;
    *handle = (uintptr_t)call;
    return true;
}

bool vbsf_chomp(uint64_t handle, uint64_t *why)
{
    AVPacket *p = ((struct ViveBsfCall *)(uintptr_t)handle)->input;
    uint64_t size;
    bool ok = vive_bsf_chomp(p->data, p->size, &size);
    BSF_EVENT("chomp", ok ? 0 : AVERROR_INVALIDDATA);
    if (!ok)
        return vbsf_result(AVERROR_INVALIDDATA, why);
    p->size = size;
    return true;
}

bool vbsf_prefix(uint64_t handle, uint64_t all, uint64_t *prefix, uint64_t *size, uint64_t *why)
{
    struct ViveBsfCall *call = (void *)(uintptr_t)handle;
    const AVCodecParameters *par = call->ctx->par_in;
    const AVPacket *p = call->input;
    bool ok = vive_bsf_prefix(p->data, p->size, 0, p->size, par->extradata, par->extradata_size,
                              0, par->extradata_size, all, p->flags & AV_PKT_FLAG_KEY, prefix);
    BSF_EVENT("prefix", ok ? 0 : AVERROR(ERANGE));
    if (!ok)
        return vbsf_result(AVERROR(ERANGE), why);
    *size = p->size;
    return true;
}

bool vbsf_allocate(uint64_t handle, uint64_t size, uint64_t *allocated, uint64_t *why)
{
    AVPacket *out = ((struct ViveBsfCall *)(uintptr_t)handle)->output;
    int ret = av_new_packet(out, size);
    BSF_EVENT("allocate", ret);
    if (!vbsf_result(ret, why))
        return false;
    *allocated = (uintptr_t)out;
    return true;
}

bool vbsf_props(uint64_t handle, uint64_t allocated, uint64_t *why)
{
    const AVPacket *in = ((struct ViveBsfCall *)(uintptr_t)handle)->input;
    int ret = av_packet_copy_props((AVPacket *)(uintptr_t)allocated, in);
    BSF_EVENT("props", ret);
    return vbsf_result(ret, why);
}

bool vbsf_fill(uint64_t handle, uint64_t allocated, uint64_t *why)
{
    const struct ViveBsfCall *call = (void *)(uintptr_t)handle;
    const AVCodecParameters *par = call->ctx->par_in;
    AVPacket *out = (void *)(uintptr_t)allocated;
    uint64_t written;
    bool ok = vive_bsf_prepend(par->extradata, par->extradata_size, call->input->data, call->input->size,
                               out->data, out->size, &written) && written == out->size;
    BSF_EVENT("fill", ok ? 0 : AVERROR_INVALIDDATA);
    return vbsf_result(ok ? 0 : AVERROR_INVALIDDATA, why);
}

bool vbsf_forward(uint64_t handle)
{
    struct ViveBsfCall *call = (void *)(uintptr_t)handle;
    av_packet_move_ref(call->output, call->input);
    BSF_EVENT("forward", 0);
    return true;
}

bool vbsf_unref_input(uint64_t handle)
{
    av_packet_unref(((struct ViveBsfCall *)(uintptr_t)handle)->input);
    BSF_EVENT("unref_input", 0);
    return true;
}

bool vbsf_unref_output(uint64_t allocated)
{
    av_packet_unref((AVPacket *)(uintptr_t)allocated);
    BSF_EVENT("unref_output", 0);
    return true;
}
