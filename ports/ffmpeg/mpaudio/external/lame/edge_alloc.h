/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Refuse selected FFmpeg allocations while a real LAME handle is live. */
static int deny_plane, plane_number, deny_dsp, deny_side;
static void *edge_plane(size_t elements, size_t size)
{
    int deny = ++plane_number == deny_plane;
    if (deny) av_max_alloc(1);
    void *memory = av_malloc_array(elements, size);
    if (deny) av_max_alloc(INT_MAX);
    return memory;
}
static AVFloatDSPContext *edge_dsp(int strict)
{
    if (deny_dsp) av_max_alloc(1);
    AVFloatDSPContext *dsp = avpriv_float_dsp_alloc(strict);
    if (deny_dsp) av_max_alloc(INT_MAX);
    return dsp;
}
static uint8_t *edge_side(AVPacket *pkt, enum AVPacketSideDataType type, size_t size)
{
    if (deny_side) av_max_alloc(1);
    uint8_t *data = av_packet_new_side_data(pkt, type, size);
    if (deny_side) av_max_alloc(INT_MAX);
    return data;
}
#define av_malloc_array edge_plane
#define avpriv_float_dsp_alloc edge_dsp
#define av_packet_new_side_data edge_side
