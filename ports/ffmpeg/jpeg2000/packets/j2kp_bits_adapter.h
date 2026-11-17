/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "j2kp_adapter.h"

bool ff_j2kp_node_get(uint64_t handle, uint64_t *parent, uint64_t *value, uint64_t *visited)
{
    Jpeg2000TgtNode *node = (Jpeg2000TgtNode *)(uintptr_t)handle;
    *parent = (uintptr_t)node->parent;
    *value = node->val;
    *visited = node->vis;
    return true;
}

bool ff_j2kp_node_set(uint64_t handle, uint64_t value, uint64_t visited)
{
    Jpeg2000TgtNode *node = (Jpeg2000TgtNode *)(uintptr_t)handle;
    node->val = value;
    node->vis = visited;
    return true;
}

static int get_bits(Jpeg2000DecoderContext *s, int n)
{
    uint64_t used, shift, value;
    av_assert0(vive_j2kp_bits(s->g.buffer, bytestream2_get_bytes_left(&s->g),
                              s->bit_index, n, &used, &shift, &value));
    bytestream2_skip(&s->g, used);
    s->bit_index = shift;
    return (int)value;
}

static void jpeg2000_flush(Jpeg2000DecoderContext *s)
{
    uint64_t used;
    av_assert0(vive_j2kp_align(s->g.buffer, bytestream2_get_bytes_left(&s->g), &used));
    bytestream2_skip(&s->g, used);
    s->bit_index = 8;
}

static int tag_tree_decode(Jpeg2000DecoderContext *s, Jpeg2000TgtNode *node, int threshold)
{
    uint64_t path[30], used, shift, value;
    if (!node) {
        av_log(s->avctx, AV_LOG_ERROR, "missing node\n");
        return AVERROR_INVALIDDATA;
    }
    av_assert0(vive_j2kp_tree(s->g.buffer, bytestream2_get_bytes_left(&s->g),
                              (uint8_t *)path, sizeof(path), s->bit_index, (uintptr_t)node,
                              threshold, HAVE_BIGENDIAN, &used, &shift, &value));
    bytestream2_skip(&s->g, used);
    s->bit_index = shift;
    return (int)value;
}
