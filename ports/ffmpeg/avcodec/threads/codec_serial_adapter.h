/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_CODEC_SERIAL_LOCAL
#include VIVE_CODEC_SERIAL_LOCAL
#else
#include <vive_codec_threads.h>
#endif
#include "libavutil/avassert.h"

typedef struct SerialCall {
    AVCodecContext *ctx;
    void *arg;
    int (*action)(AVCodecContext *, void *);
    int (*indexed)(AVCodecContext *, void *, int, int);
} SerialCall;

bool ff_cs_action(uint64_t call, uint64_t offset, uint64_t *result)
{
    const SerialCall *a = (const SerialCall *)(uintptr_t)call;
    *result = (uint32_t)a->action(a->ctx, FF_PTR_ADD((char *)a->arg, (size_t)offset));
    return true;
}
bool ff_cs_indexed(uint64_t call, uint64_t index, uint64_t *result)
{
    const SerialCall *a = (const SerialCall *)(uintptr_t)call;
    *result = (uint32_t)a->indexed(a->ctx, a->arg, (int)index, 0);
    return true;
}
bool ff_cs_store(uint64_t address, uint64_t index, uint64_t value)
{
    ((int *)(uintptr_t)address)[index] = (int32_t)value;
    return true;
}
bool ff_cs_finish(void) { emms_c(); return true; }

int avcodec_default_execute(AVCodecContext *ctx, int (*action)(AVCodecContext *, void *),
                            void *arg, int *results, int count, int size)
{
    const SerialCall call = {ctx, arg, action, NULL};
    av_assert0(vive_codec_serial_jobs((uintptr_t)&call, (uintptr_t)results, (size_t)count, (size_t)size, 0));
    return 0;
}
int avcodec_default_execute2(AVCodecContext *ctx, int (*indexed)(AVCodecContext *, void *, int, int),
                             void *arg, int *results, int count)
{
    const SerialCall call = {ctx, arg, NULL, indexed};
    av_assert0(vive_codec_serial_jobs((uintptr_t)&call, (uintptr_t)results, (uint32_t)count, 0, 1));
    return 0;
}
