/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
#include "vp3_decoder_adapter.h"

static inline AVCodecContext *vp3_codec(uint64_t id) { return (void *)(uintptr_t)id; }
static inline Vp3DecodeContext *vp3_private(uint64_t id) { return vp3_codec(id)->priv_data; }

typedef struct VP3Array {
    void *slot;
    size_t element;
} VP3Array;

static inline VP3Array vp3_array(Vp3DecodeContext *s, unsigned id)
{
#define ARRAY(field) (VP3Array){ &(field), sizeof(*(field)) }
    switch (id) {
    case 0: return ARRAY(s->superblock_coding);
    case 1: return ARRAY(s->all_fragments);
    case 2: return ARRAY(s->kf_coded_fragment_list);
    case 3: return ARRAY(s->nkf_coded_fragment_list);
    case 4: return ARRAY(s->dct_tokens_base);
    case 5: return ARRAY(s->motion_val[0]);
    case 6: return ARRAY(s->motion_val[1]);
    case 7: return ARRAY(s->superblock_fragments);
    case 8: return ARRAY(s->macroblock_coding);
    default: return ARRAY(s->dc_pred_row);
    }
#undef ARRAY
}

bool ff_vp3_free_array(uint64_t id, uint64_t index)
{
    av_freep(vp3_array(vp3_private(id), index).slot);
    return true;
}

bool ff_vp3_alloc_array(uint64_t id, uint64_t index, uint64_t count, uint64_t clear, uint64_t *ok)
{
    VP3Array arr = vp3_array(vp3_private(id), index);
    void *storage = clear ? av_calloc(count, arr.element) : av_malloc_array(count, arr.element);
    memcpy(arr.slot, &storage, sizeof(storage));
    *ok = !!storage;
    return true;
}

bool ff_vp3_invalidate_counts(uint64_t id)
{
    Vp3DecodeContext *s = vp3_private(id);
    memset(s->num_kf_coded_fragment, -1, sizeof(s->num_kf_coded_fragment));
    return true;
}

bool ff_vp3_drop_frame(uint64_t id, uint64_t slot)
{
    Vp3DecodeContext *s = vp3_private(id);
    ProgressFrame *frames[] = { &s->golden_frame, &s->last_frame, &s->current_frame };
    ff_progress_frame_unref(frames[slot]);
    return true;
}

bool ff_vp3_close_tables(uint64_t id)
{
    Vp3DecodeContext *s = vp3_private(id);
    av_freep(&s->edge_emu_buffer);
    s->theora_tables = 0;
    return true;
}

bool ff_vp3_release_vlcs(uint64_t id)
{
    Vp3DecodeContext *s = vp3_private(id);
    av_refstruct_unref(&s->coeff_vlc);
    return true;
}

bool ff_vp3_free_vlc(uint64_t object, uint64_t index)
{
    CoeffVLCs *vlcs = (void *)(uintptr_t)object;
    ff_vlc_free(&vlcs->vlcs[index]);
    return true;
}

static av_cold void vp3_decode_flush(AVCodecContext *ctx)
{
    av_assert0(vive_vp3_flush((uintptr_t)ctx));
}

static av_cold int vp3_decode_end(AVCodecContext *ctx)
{
    return vive_vp3_end((uintptr_t)ctx) ? 0 : AVERROR_BUG;
}

static av_cold void free_vlc_tables(AVRefStructOpaque unused, void *object)
{
    CoeffVLCs *vlcs = object;
    av_assert0(vive_vp3_free_codebooks((uintptr_t)object, FF_ARRAY_ELEMS(vlcs->vlcs)));
}
