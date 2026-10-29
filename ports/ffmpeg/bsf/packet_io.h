/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "bsf_vive.h"

#ifdef VIVE_BSF_CUSTODY_TESTS
#include <stdio.h>
#include <stdlib.h>
#define BSF_EVENT(name, code) do { if (getenv("VIVE_BSF_TRACE")) fprintf(stderr, "VIVE_BSF %s %d\n", name, code); } while (0)
#else
#define BSF_EVENT(name, code) ((void)0)
#endif

enum ViveBsfSlot { VBSF_CALLER_SLOT, VBSF_CONTEXT_SLOT, VBSF_HEAP_PACKET };

struct ViveBsfCall {
    AVBSFContext *ctx;
    AVPacket *input, *output;
    enum ViveBsfSlot slot;
    int (*transform)(AVBSFContext *, AVPacket *);
    bool claimed;
};

static _Thread_local struct ViveBsfCall *vive_bsf_current;

int ff_vive_bsf_run(AVBSFContext *ctx, AVPacket *input, AVPacket *output, unsigned option,
                    bool (*filter)(uint64_t, uint64_t *), int (*transform)(AVBSFContext *, AVPacket *))
{
    struct ViveBsfCall *previous = vive_bsf_current;
    enum ViveBsfSlot slot = !input ? VBSF_HEAP_PACKET : input == output ? VBSF_CALLER_SLOT : VBSF_CONTEXT_SLOT;
    struct ViveBsfCall call = { ctx, input, output, slot, transform, false };
    uint64_t status;
    vive_bsf_current = &call;
    bool returned = filter(option, &status);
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
static bool vbsf_take(enum ViveBsfSlot slot, uint64_t *handle, uint64_t *size, uint64_t *why)
{
    struct ViveBsfCall *call = vive_bsf_current;
    if (!call || call->claimed || slot != call->slot)
        return vbsf_result(AVERROR(EINVAL), why);
    call->claimed = true;
    int ret = slot == VBSF_HEAP_PACKET ? ff_bsf_get_packet(call->ctx, &call->input) : ff_bsf_get_packet_ref(call->ctx, call->input);
    BSF_EVENT("receive", ret);
    if (!vbsf_result(ret, why))
        return false;
    *handle = (uintptr_t)call;
    *size = call->input->size;
    return true;
}

bool vbsf_receive_inline(uint64_t kind, uint64_t *handle, uint64_t *size, uint64_t *why)
{
    if (kind > VBSF_CONTEXT_SLOT)
        return vbsf_result(AVERROR(EINVAL), why);
    return vbsf_take(kind, handle, size, why);
}

bool vbsf_receive_heap(uint64_t *handle, uint64_t *size, uint64_t *why)
{
    return vbsf_take(VBSF_HEAP_PACKET, handle, size, why);
}

bool vbsf_transform(uint64_t handle, uint64_t *why)
{
    struct ViveBsfCall *call = (void *)(uintptr_t)handle;
    int ret = call->transform(call->ctx, call->input);
    BSF_EVENT("transform", ret);
    return vbsf_result(ret, why);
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

bool vbsf_movtext(uint64_t handle, uint64_t *why)
{
    AVPacket *p = ((struct ViveBsfCall *)(uintptr_t)handle)->input;
    uint64_t skip, size;
    bool ok = vive_bsf_movtext_slice(p->data, p->size, &skip, &size);
    BSF_EVENT("movtext", ok ? 0 : AVERROR_INVALIDDATA);
    if (!ok)
        return vbsf_result(AVERROR_INVALIDDATA, why);
    p->data += skip;
    p->size = size;
    return true;
}

bool vbsf_prefix(uint64_t handle, uint64_t frequency, uint64_t *prefix, uint64_t *why)
{
    struct ViveBsfCall *call = (void *)(uintptr_t)handle;
    const AVCodecParameters *par = call->ctx->par_in;
    const AVPacket *p = call->input;
    bool ok = vive_bsf_prefix(p->data, p->size, 0, p->size, par->extradata, par->extradata_size,
                              0, par->extradata_size, frequency, (unsigned)p->flags, prefix);
    BSF_EVENT("prefix", ok ? 0 : AVERROR(ERANGE));
    if (!ok)
        return vbsf_result(AVERROR(ERANGE), why);
    return true;
}

bool vbsf_allocate(uint64_t handle, uint64_t size, uint64_t *allocated, uint64_t *why)
{
    AVPacket *out = ((struct ViveBsfCall *)(uintptr_t)handle)->output;
    int ret = av_new_packet(out, size);
    BSF_EVENT("allocate", ret);
    if (!vbsf_result(ret, why)) {
        av_packet_unref(out);
        return false;
    }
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

bool vbsf_text_fill(uint64_t handle, uint64_t allocated, uint64_t *why)
{
    const AVPacket *in = ((struct ViveBsfCall *)(uintptr_t)handle)->input;
    AVPacket *out = (void *)(uintptr_t)allocated;
    uint64_t written;
    bool ok = vive_bsf_textmov_write(in->data, in->size, out->data, out->size, &written) && written == out->size;
    BSF_EVENT("textmov", ok ? 0 : AVERROR_INVALIDDATA);
    return vbsf_result(ok ? 0 : AVERROR_INVALIDDATA, why);
}

bool vbsf_forward(uint64_t handle)
{
    struct ViveBsfCall *call = (void *)(uintptr_t)handle;
    av_packet_move_ref(call->output, call->input);
    BSF_EVENT("forward", 0);
    return true;
}

bool vbsf_imx_fill(uint64_t handle, uint64_t allocated, uint64_t *why)
{
    const AVPacket *in = ((struct ViveBsfCall *)(uintptr_t)handle)->input;
    AVPacket *out = (void *)(uintptr_t)allocated;
    bool ok = vive_bsf_imx_write(in->data, in->size, out->data, out->size);
    BSF_EVENT("imxdump", ok ? 0 : AVERROR_INVALIDDATA);
    return vbsf_result(ok ? 0 : AVERROR_INVALIDDATA, why);
}

bool vbsf_unref_input(uint64_t handle)
{
    av_packet_unref(((struct ViveBsfCall *)(uintptr_t)handle)->input);
    BSF_EVENT("unref_input", 0);
    return true;
}

bool vbsf_free_input(uint64_t handle)
{
    av_packet_free(&((struct ViveBsfCall *)(uintptr_t)handle)->input);
    BSF_EVENT("free_input", 0);
    return true;
}

bool vbsf_unref_output(uint64_t allocated)
{
    av_packet_unref((AVPacket *)(uintptr_t)allocated);
    BSF_EVENT("unref_output", 0);
    return true;
}
