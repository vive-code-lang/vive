/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "picture_flow_api.h"
#define VPICTURE_JOIN(tag, name) vpic_##tag##_##name
#define VPICTURE_BIND(tag, name) VPICTURE_JOIN(tag, name)
#define VPICTURE(name) VPICTURE_BIND(VIVE_PICTURE_TAG, name)

typedef struct {
    AVFilterFormatsConfig **in, **out;
    const enum AVSampleFormat *samples;
    const enum AVPixelFormat *pixels;
} VPictureFormats;
static AVFilterContext *vpic_context(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
bool VPICTURE(input_formats)(uint64_t h, uint64_t *status)
{
    VPictureFormats *f = (VPictureFormats *)(uintptr_t)h;
    *status = ff_formats_ref(ff_make_sample_format_list(f->samples), &f->in[0]->formats);
    return true;
}
bool VPICTURE(output_formats)(uint64_t h, uint64_t *status)
{
    VPictureFormats *f = (VPictureFormats *)(uintptr_t)h;
    *status = ff_formats_ref(ff_make_pixel_format_list(f->pixels), &f->out[0]->formats);
    return true;
}
bool VPICTURE(downstream)(uint64_t h, uint64_t *rc) { *rc = ff_outlink_get_status(vpic_context(h)->outputs[0]); return true; }
bool VPICTURE(stop)(uint64_t h, uint64_t rc) { ff_inlink_set_status(vpic_context(h)->inputs[0], (int)rc); return true; }
bool VPICTURE(consume)(uint64_t h, uint64_t count, uint64_t *raw, uint64_t *rc)
{
    AVFrame *f = NULL;
    *rc = ff_inlink_consume_samples(vpic_context(h)->inputs[0], (int)count, (int)count, &f);
    *raw = (uintptr_t)f;
    return true;
}
bool VPICTURE(draw)(uint64_t h, uint64_t raw, uint64_t *rc)
{
    *rc = VIVE_PICTURE_DRAW(vpic_context(h)->inputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
bool VPICTURE(queued)(uint64_t h, uint64_t *n) { *n = ff_inlink_queued_samples(vpic_context(h)->inputs[0]); return true; }
bool VPICTURE(ready)(uint64_t h, uint64_t p) { ff_filter_set_ready(vpic_context(h), (int)p); return true; }
bool VPICTURE(terminal)(uint64_t h, uint64_t *changed, uint64_t *rc, uint64_t *pts)
{
    int status = 0; int64_t time = 0;
    *changed = ff_inlink_acknowledge_status(vpic_context(h)->inputs[0], &status, &time);
    *rc = status; *pts = time;
    return true;
}
bool VPICTURE(forward)(uint64_t h, uint64_t rc, uint64_t pts)
{
    ff_outlink_set_status(vpic_context(h)->outputs[0], (int)rc, (int64_t)pts);
    return true;
}
bool VPICTURE(wanted)(uint64_t h, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vpic_context(h)->outputs[0]); return true; }
bool VPICTURE(request)(uint64_t h) { ff_inlink_request_frame(vpic_context(h)->inputs[0]); return true; }
#undef VPICTURE
#undef VPICTURE_BIND
#undef VPICTURE_JOIN
#undef VIVE_PICTURE_DRAW
#undef VIVE_PICTURE_TAG
