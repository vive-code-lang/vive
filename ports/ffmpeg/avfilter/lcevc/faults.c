/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Replace individual SDK results in the registered filter. All other SDK and
 * FFmpeg calls use the real libraries, including picture allocation/decode. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <LCEVC/lcevc_dec.h>
#include "libavfilter/filters.h"
#include "libavutil/frame.h"

#define PROBE_SIGNATURE(fn) __typeof__(fn) probe_##fn
PROBE_SIGNATURE(LCEVC_CreateDecoder);
PROBE_SIGNATURE(LCEVC_ConfigureDecoderInt);
PROBE_SIGNATURE(LCEVC_InitializeDecoder);
PROBE_SIGNATURE(LCEVC_FlushDecoder);
PROBE_SIGNATURE(LCEVC_SynchronizeDecoder);
PROBE_SIGNATURE(LCEVC_AllocPictureExternal);
PROBE_SIGNATURE(LCEVC_FreePicture);
PROBE_SIGNATURE(LCEVC_SendDecoderEnhancementData);
PROBE_SIGNATURE(LCEVC_SendDecoderBase);
PROBE_SIGNATURE(LCEVC_SendDecoderPicture);
PROBE_SIGNATURE(LCEVC_ReceiveDecoderPicture);
PROBE_SIGNATURE(LCEVC_GetPictureDesc);
PROBE_SIGNATURE(LCEVC_DestroyDecoder);
PROBE_SIGNATURE(ff_inlink_consume_frame);
PROBE_SIGNATURE(ff_filter_frame);
PROBE_SIGNATURE(av_frame_free);
PROBE_SIGNATURE(av_frame_copy_props);

static const char *fault;
static int fired, pictures, presentations, double_release, premature, destroyed, before_destroy;
static int created_decoders, initialized_decoders, invalid_teardown;
static uint8_t *new_picture, *sdk_destination;
static AVFrame *held_destination, *received_input;
static int received_input_freed;

static void finish(void)
{
    fprintf(stderr, "LCEVC_FAULT %d %d %d %d %d %d %d %d\n", fired, before_destroy, presentations,
            double_release, premature, destroyed, received_input && !received_input_freed, invalid_teardown);
    av_frame_free(&held_destination);
    /* The original filter leaks a rejected consumed input. Release the saved
     * reference once the decoder and graph are gone. */
    if (received_input && !received_input_freed)
        av_frame_free(&received_input);
}

static int inject(const char *at)
{
    if (!fault) {
        fault = getenv("VIVE_LCEVC_FAULT");
        if (!fault)
            fault = "";
        atexit(finish);
    }
    if (!fired && !strcmp(fault, at)) {
        fired = 1;
        return 1;
    }
    return 0;
}

int probe_ff_inlink_consume_frame(AVFilterLink *link, AVFrame **frame)
{
    int ret = ff_inlink_consume_frame(link, frame);
    if (ret > 0 && !received_input)
        received_input = *frame;
    return ret;
}
LCEVC_ReturnCode probe_LCEVC_CreateDecoder(LCEVC_DecoderHandle *d, LCEVC_AccelContextHandle accel)
{
    if (inject("init-create"))
        return LCEVC_Error;
    LCEVC_ReturnCode r = LCEVC_CreateDecoder(d, accel);
    created_decoders += r == LCEVC_Success;
    return r;
}
LCEVC_ReturnCode probe_LCEVC_ConfigureDecoderInt(LCEVC_DecoderHandle d, const char *name, int32_t value)
{
    return inject("init-option") ? LCEVC_Error : LCEVC_ConfigureDecoderInt(d, name, value);
}
LCEVC_ReturnCode probe_LCEVC_InitializeDecoder(LCEVC_DecoderHandle d)
{
    LCEVC_ReturnCode r = LCEVC_ConfigureDecoderInt(d, "dither_seed", 0x5345);
    if (r == LCEVC_Success)
        r = LCEVC_InitializeDecoder(d);
    initialized_decoders += r == LCEVC_Success;
    return r;
}
LCEVC_ReturnCode probe_LCEVC_FlushDecoder(LCEVC_DecoderHandle d)
{
    if (!initialized_decoders) {
        invalid_teardown++;
        return LCEVC_Error;
    }
    return LCEVC_FlushDecoder(d);
}
LCEVC_ReturnCode probe_LCEVC_SynchronizeDecoder(LCEVC_DecoderHandle d, bool drop)
{
    if (!initialized_decoders) {
        invalid_teardown++;
        return LCEVC_Error;
    }
    return LCEVC_SynchronizeDecoder(d, drop);
}
LCEVC_ReturnCode probe_LCEVC_AllocPictureExternal(LCEVC_DecoderHandle d, const LCEVC_PictureDesc *desc,
                                                  const LCEVC_PictureBufferDesc *buffer,
                                                  const LCEVC_PicturePlaneDesc *planes, LCEVC_PictureHandle *pic)
{
    LCEVC_ReturnCode r = LCEVC_AllocPictureExternal(d, desc, buffer, planes, pic);
    if (r == LCEVC_Success) {
        pictures++;
        new_picture = planes[0].firstSample;
    }
    return r;
}
LCEVC_ReturnCode probe_LCEVC_FreePicture(LCEVC_DecoderHandle d, LCEVC_PictureHandle pic)
{
    LCEVC_ReturnCode r = LCEVC_FreePicture(d, pic);
    if (r == LCEVC_Success)
        pictures--;
    return r;
}
LCEVC_ReturnCode probe_LCEVC_SendDecoderEnhancementData(LCEVC_DecoderHandle d, uint64_t ts,
                                                        const uint8_t *data, uint32_t size)
{
    if (inject("enhancement"))
        return LCEVC_Error;
    if (inject("again-enhancement"))
        return LCEVC_Again;
    return LCEVC_SendDecoderEnhancementData(d, ts, data, size);
}
LCEVC_ReturnCode probe_LCEVC_SendDecoderPicture(LCEVC_DecoderHandle d, LCEVC_PictureHandle pic)
{
    if (inject("again-send-output"))
        return LCEVC_Again;
    if (inject("send-output"))
        return LCEVC_Error;
    LCEVC_ReturnCode r = LCEVC_SendDecoderPicture(d, pic);
    if (r == LCEVC_Success)
        sdk_destination = new_picture;
    return r;
}
LCEVC_ReturnCode probe_LCEVC_SendDecoderBase(LCEVC_DecoderHandle d, uint64_t ts, LCEVC_PictureHandle pic,
                                             uint32_t timeout_us, void *user)
{
    return inject("again-base") ? LCEVC_Again : LCEVC_SendDecoderBase(d, ts, pic, timeout_us, user);
}
LCEVC_ReturnCode probe_LCEVC_ReceiveDecoderPicture(LCEVC_DecoderHandle d, LCEVC_PictureHandle *pic,
                                                   LCEVC_DecodeInformation *info)
{
    if (inject("again-output"))
        return LCEVC_Again;
    LCEVC_ReturnCode r = LCEVC_ReceiveDecoderPicture(d, pic, info);
    if (r == LCEVC_Success)
        sdk_destination = NULL;
    return r;
}
LCEVC_ReturnCode probe_LCEVC_GetPictureDesc(LCEVC_DecoderHandle d, LCEVC_PictureHandle pic,
                                            LCEVC_PictureDesc *desc)
{
    LCEVC_ReturnCode r = LCEVC_GetPictureDesc(d, pic, desc);
    return inject("descriptor") ? LCEVC_Error : r;
}
void probe_LCEVC_DestroyDecoder(LCEVC_DecoderHandle d)
{
    before_destroy = pictures;
    if (!created_decoders) {
        invalid_teardown++;
        return;
    }
    LCEVC_DestroyDecoder(d);
    created_decoders--;
    initialized_decoders -= initialized_decoders != 0;
    sdk_destination = NULL;
    destroyed++;
}
int probe_av_frame_copy_props(AVFrame *dst, const AVFrame *src)
{
    return inject("properties") ? AVERROR(ENOMEM) : av_frame_copy_props(dst, src);
}
int probe_ff_filter_frame(AVFilterLink *link, AVFrame *frame)
{
    presentations++;
    if (inject("downstream")) {
        /* The receiver owns the frame on error. Keep that reference live so
         * a second release is observable without dereferencing freed memory. */
        held_destination = frame;
        return AVERROR(ENOMEM);
    }
    return ff_filter_frame(link, frame);
}
void probe_av_frame_free(AVFrame **frame)
{
    if (*frame && *frame == received_input)
        received_input_freed = 1;
    if (*frame && held_destination == *frame) {
        double_release++;
        *frame = NULL;
    } else if (*frame && sdk_destination && (*frame)->data[0] == sdk_destination) {
        premature++;
        held_destination = *frame;
        *frame = NULL;
    } else {
        av_frame_free(frame);
    }
}
