/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_picture_metadata.h>

bool ff_vive_pic_receive(uint64_t ctx, uint64_t handle, uint64_t *size, uint64_t *error)
{
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    int ret = ff_bsf_get_packet_ref((AVBSFContext *)(uintptr_t)ctx, p);
    if (ret < 0) {
        *error = -(int64_t)ret;
        return false;
    }
    *size = p->size;
    return true;
}

bool ff_vive_pic_writable(uint64_t handle, uint64_t *error)
{
    int ret = av_packet_make_writable((AVPacket *)(uintptr_t)handle);
    if (ret < 0)
        *error = -(int64_t)ret;
    return ret >= 0;
}

bool ff_vive_pic_unref(uint64_t handle)
{
    av_packet_unref((AVPacket *)(uintptr_t)handle);
    return true;
}

bool ff_vive_pic_slice(uint64_t handle, uint64_t offset, uint64_t length)
{
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    p->data += offset;
    p->size = length;
    return true;
}
