/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "frame.h"
#include <stdbool.h>
typedef uint64_t W;
static AvFrameImage *frame(W ptr) {return (AvFrameImage *)(uintptr_t)ptr;}
bool vive_f_drop_sides(W ptr) {av_drop_ptr(&frame(ptr)->side);return true;}
bool vive_f_shape(W ptr,W *fixed,W *extra,W *array) {*fixed=8;*extra=frame(ptr)->count;*array=(uintptr_t)frame(ptr)->extra;return true;}
bool vive_f_plane_slot(W ptr,W i,W *slot) {
    AvFrameImage *f=frame(ptr);
    if(i>=8+f->count)return false;
    *slot=(uintptr_t)(i<8?&f->fixed[i]:&f->extra[i-8]);return true;
}
bool vive_f_drop_slot(W slot) {av_drop_view((AvView **)(uintptr_t)slot);return true;}
bool vive_f_free_extra(W ptr) {free(frame(ptr)->extra);frame(ptr)->extra=NULL;return true;}
bool vive_f_drop_meta(W ptr) {av_drop_ptr(&frame(ptr)->metadata);return true;}
bool vive_f_hw_slot(W ptr,W *out) {*out=(uintptr_t)&frame(ptr)->hardware;return true;}
bool vive_f_opaque_slot(W ptr,W *out) {*out=(uintptr_t)&frame(ptr)->opaque;return true;}
bool vive_f_drop_private(W ptr) {av_drop_ptr(&frame(ptr)->private_data);return true;}
bool vive_f_external_data(W ptr,W *out) {*out=frame(ptr)->external_data!=NULL;return true;}
bool vive_f_free_data(W ptr) {av_drop_ptr(&frame(ptr)->external_data);return true;}
bool vive_f_drop_layout(W ptr) {av_drop_ptr(&frame(ptr)->layout);return true;}
bool vive_f_defaults(W ptr) {AvFrameImage *f=frame(ptr);memset(f,0,sizeof(*f));f->format=-1;return true;}
