/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vvas_setup_layout(uint64_t job, uint64_t *idr, uint64_t *nal, uint64_t *address, uint64_t *width,
                       uint64_t *blocks, uint64_t *shift, uint64_t *bottom)
{
    FFViveAvcSlice *q = vvas_slice(job);
    H264Context *h = q->h;
    av_assert1(h->mb_num == h->mb_width * h->mb_height);
    *idr = h->picture_idr;
    *nal = q->nal->type;
    *address = q->sl->first_mb_addr;
    *width = h->mb_width;
    *blocks = h->mb_num;
    *shift = FIELD_OR_MBAFF_PICTURE(h);
    *bottom = h->picture_structure == PICT_BOTTOM_FIELD;
    return true;
}

bool vvas_setup_position(uint64_t job, uint64_t x, uint64_t y)
{
    FFViveAvcSlice *q = vvas_slice(job);
    q->sl->resync_mb_x = q->sl->mb_x = x;
    q->sl->resync_mb_y = q->sl->mb_y = y;
    av_assert1(q->sl->mb_y < q->h->mb_height);
    return true;
}

bool vvas_setup_build_refs(uint64_t job, uint64_t *status)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *status = ff_h264_build_ref_list(q->h, q->sl);
    return true;
}

bool vvas_setup_prediction(uint64_t job, uint64_t *weighted, uint64_t *kind, uint64_t *aff, uint64_t *spatial)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *weighted = q->h->ps.pps->weighted_bipred_idc;
    *kind = q->sl->slice_type_nos;
    *aff = FRAME_MBAFF(q->h);
    *spatial = q->sl->direct_spatial_mv_pred;
    return true;
}

bool vvas_setup_weights(uint64_t job, uint64_t field)
{
    FFViveAvcSlice *q = vvas_slice(job);
    implicit_weight_table(q->h, q->sl, (int)field);
    return true;
}

bool vvas_setup_distances(uint64_t job)
{
    FFViveAvcSlice *q = vvas_slice(job);
    ff_h264_direct_dist_scale_factor(q->h, q->sl);
    return true;
}

bool vvas_setup_direct_refs(uint64_t job)
{
    FFViveAvcSlice *q = vvas_slice(job);
    ff_h264_direct_ref_list_init(q->h, q->sl);
    return true;
}

bool vvas_setup_counts(uint64_t job, uint64_t *current, uint64_t *row, uint64_t *rows,
                       uint64_t *lists, uint64_t *shorts, uint64_t *longs, uint64_t *kind)
{
    FFViveAvcSlice *q = vvas_slice(job);
    *current = q->h->current_slice;
    *row = q->sl->resync_mb_y;
    *rows = MAX_SLICES;
    *lists = q->sl->list_count;
    *shorts = q->h->short_ref_count;
    *longs = q->h->long_ref_count;
    *kind = q->sl->slice_type_nos;
    return true;
}

bool vvas_setup_number(uint64_t job, uint64_t number, uint64_t previous, uint64_t current,
                       uint64_t row, uint64_t *neighbor)
{
    FFViveAvcSlice *q = vvas_slice(job);
    q->h->current_slice = q->sl->slice_num = number;
    q->h->slice_row[previous] = row;
    *neighbor = q->h->slice_row[current];
    return true;
}

bool vvas_setup_map(uint64_t job, uint64_t list, uint64_t count, uint64_t shorts, uint64_t longs)
{
    FFViveAvcSlice *q = vvas_slice(job);
    int *row = q->h->ref2frm[q->sl->slice_num & (MAX_SLICES - 1)][list];
    return vive_avc_slice_ref_map((uint8_t *)row, sizeof(q->h->ref2frm[0][0]),
                                  job, list, count, shorts, longs, HAVE_BIGENDIAN);
}

bool vvas_ref_source(uint64_t job, uint64_t list, uint64_t index, uint64_t *present, uint64_t *identity)
{
    const H264Ref *ref = &vvas_slice(job)->sl->ref_list[list][index];
    AVBufferRef *buf = ref->parent->f->buf[0];
    *present = !!buf;
    *identity = buf ? (uintptr_t)buf->buffer : 0;
    return true;
}

bool vvas_ref_buffer(uint64_t job, uint64_t long_list, uint64_t index, uint64_t *present, uint64_t *identity)
{
    H264Context *h = vvas_slice(job)->h;
    H264Picture *p = long_list ? h->long_ref[index] : h->short_ref[index];
    *present = !!p;
    *identity = p ? (uintptr_t)p->f->buf[0]->buffer : 0;
    return true;
}

bool vvas_ref_flags(uint64_t job, uint64_t list, uint64_t index, uint64_t *flags)
{
    *flags = vvas_slice(job)->sl->ref_list[list][index].reference;
    return true;
}

bool vvas_setup_list_count(uint64_t job, uint64_t list, uint64_t *count)
{
    *count = vvas_slice(job)->sl->ref_count[list];
    return true;
}

bool vvas_setup_ref_gray(uint64_t job, uint64_t list, uint64_t index, uint64_t *gray)
{
    *gray = vvas_slice(job)->sl->ref_list[list][index].parent->gray;
    return true;
}

bool vvas_setup_gray(uint64_t job, uint64_t intra, uint64_t gray)
{
    FFViveAvcSlice *q = vvas_slice(job);
    q->h->cur_pic_ptr->gray = gray;
    if (intra)
        q->h->non_gray = 1;
    return true;
}

bool vvas_setup_message(uint64_t job, uint64_t reason, uint64_t value, uint64_t count)
{
    AVCodecContext *log = vvas_slice(job)->h->avctx;
    switch (reason) {
    case 0: av_log(log, AV_LOG_ERROR, "Invalid mix of IDR and non-IDR slices\n"); break;
    case 1: av_log(log, AV_LOG_ERROR, "first_mb_in_slice overflow\n"); break;
    case 2: av_log(log, AV_LOG_ERROR, "Too many slices (%d)\n", (int)value); break;
    case 3: av_log(log, AV_LOG_WARNING, "Possibly too many slices (%d >= %d), increase MAX_SLICES and recompile if there are artifacts\n", (int)value, (int)count); break;
    }
    return true;
}

static int ff_vive_avc_slice_position(H264Context *h, H264SliceContext *sl, const H2645NAL *nal)
{
    FFViveAvcSlice q = { h, sl, nal };
    uint64_t result;
    return vive_avc_slice_position((uintptr_t)&q, AVERROR_INVALIDDATA, &result) ? (int)result : AVERROR_INVALIDDATA;
}

static int ff_vive_avc_slice_publish(H264Context *h, H264SliceContext *sl, const H2645NAL *nal)
{
    FFViveAvcSlice q = { h, sl, nal };
    uint64_t result;
    return vive_avc_slice_publish((uintptr_t)&q, AVERROR_PATCHWELCOME, &result) ? (int)result : AVERROR_INVALIDDATA;
}

bool vvas_setup_debug(uint64_t job)
{
    FFViveAvcSlice *q = vvas_slice(job);
    H264Context *h = q->h;
    H264SliceContext *sl = q->sl;
    const H2645NAL *nal = q->nal;
    if (h->avctx->debug & FF_DEBUG_PICT_INFO) {
        av_log(h->avctx, AV_LOG_DEBUG,
               "slice:%d %c mb:%d %c%s%s frame:%d poc:%d/%d ref:%d/%d qp:%d loop:%d:%d:%d weight:%d%s %s\n",
               sl->slice_num,
               (h->picture_structure == PICT_FRAME ? 'F' : h->picture_structure == PICT_TOP_FIELD ? 'T' : 'B'),
               sl->mb_y * h->mb_width + sl->mb_x,
               av_get_picture_type_char(sl->slice_type),
               sl->slice_type_fixed ? " fix" : "",
               nal->type == H264_NAL_IDR_SLICE ? " IDR" : "",
               h->poc.frame_num,
               h->cur_pic_ptr->field_poc[0],
               h->cur_pic_ptr->field_poc[1],
               sl->ref_count[0], sl->ref_count[1],
               sl->qscale,
               sl->deblocking_filter,
               sl->slice_alpha_c0_offset, sl->slice_beta_offset,
               sl->pwt.use_weight,
               sl->pwt.use_weight == 1 && sl->pwt.use_weight_chroma ? "c" : "",
               sl->slice_type == AV_PICTURE_TYPE_B ? (sl->direct_spatial_mv_pred ? "SPAT" : "TEMP") : "");
    }

    return true;
}
