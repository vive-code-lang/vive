/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_nal_packet.h>

static H2645RBSP *vive_rbsp(uint64_t handle)
{
    return (H2645RBSP *)(uintptr_t)handle;
}

bool ff_vive_rbsp_unref(uint64_t handle)
{
    H2645RBSP *rbsp = vive_rbsp(handle);
    av_buffer_unref(&rbsp->rbsp_buffer_ref);
    rbsp->rbsp_buffer = NULL;
    return true;
}

bool ff_vive_rbsp_free(uint64_t handle)
{
    av_freep(&vive_rbsp(handle)->rbsp_buffer);
    return true;
}

bool ff_vive_rbsp_allocate(uint64_t handle, uint64_t capacity)
{
    H2645RBSP *rbsp = vive_rbsp(handle);
    rbsp->rbsp_buffer = av_mallocz(capacity);
    return rbsp->rbsp_buffer != NULL;
}

bool ff_vive_rbsp_reference(uint64_t handle, uint64_t capacity)
{
    H2645RBSP *rbsp = vive_rbsp(handle);
    rbsp->rbsp_buffer_ref = av_buffer_create(rbsp->rbsp_buffer, capacity, NULL, NULL, 0);
    return rbsp->rbsp_buffer_ref != NULL;
}

bool ff_vive_rbsp_capacity(uint64_t handle, uint64_t capacity)
{
    vive_rbsp(handle)->rbsp_buffer_alloc_size = capacity;
    return true;
}

bool ff_vive_rbsp_zero(uint64_t handle, uint64_t offset)
{
    memset(vive_rbsp(handle)->rbsp_buffer + offset, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}
