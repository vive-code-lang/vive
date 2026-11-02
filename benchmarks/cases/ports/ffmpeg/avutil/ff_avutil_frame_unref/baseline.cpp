// SPDX-License-Identifier: LGPL-2.1-or-later
#include "frame.h"
extern "C" bool unref_frame(uint64_t handle,uint64_t *out) {
    auto *frame=reinterpret_cast<AvFrameImage *>(handle);
    if(frame) {
        av_drop_ptr(&frame->side);
        for(auto &slot:frame->fixed) av_drop_view(&slot);
        for(size_t i=0;frame->extra && i<frame->count;++i) av_drop_view(&frame->extra[i]);
        free(frame->extra);
        av_drop_ptr(&frame->metadata);
        av_drop_view(&frame->hardware);av_drop_view(&frame->opaque);
        av_drop_ptr(&frame->private_data);av_drop_ptr(&frame->external_data);av_drop_ptr(&frame->layout);
        *frame={};frame->format=-1;
    }
    *out=0;return true;
}
