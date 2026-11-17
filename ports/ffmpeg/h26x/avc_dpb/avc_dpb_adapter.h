/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_DPB_LOCAL
#include VIVE_AVC_DPB_LOCAL
#else
#include "vive_avc_dpb.h"
#endif

#include "lists_adapter.h"
#include "store_adapter.h"
#include "reorder_adapter.h"
#include "syntax_adapter.h"
#include "marking_adapter.h"

int ff_h264_execute_ref_pic_marking(H264Context *h)
{
    return avc_execute_ref_pic_marking(h);
}
int ff_h264_decode_ref_pic_list_reordering(H264SliceContext *sl, void *logctx)
{
    return avc_decode_ref_pic_list_reordering(sl, logctx);
}
int ff_h264_decode_ref_pic_marking(H264SliceContext *sl, GetBitContext *gb,
                                   const H2645NAL *nal, void *logctx)
{
    return avc_decode_ref_pic_marking(sl, gb, nal, logctx);
}
