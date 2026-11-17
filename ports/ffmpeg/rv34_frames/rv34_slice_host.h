/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_rv34_driver_dimensions(uint64_t ctx, uint64_t *width, uint64_t *height, uint64_t *columns,
                                    uint64_t *rows, uint64_t *pitch, uint64_t *x, uint64_t *y, uint64_t *reinit)
{
    const MpegEncContext *s = &rv34_driver_job(ctx)->r->s;
    *width = s->width;
    *height = s->height;
    *columns = s->mb_width;
    *rows = s->mb_height;
    *pitch = s->mb_stride;
    *x = s->mb_x;
    *y = s->mb_y;
    *reinit = s->context_reinit;
    return true;
}

bool ff_vive_rv34_driver_picture(uint64_t ctx, uint64_t *current, uint64_t *last, uint64_t *next,
                                 uint64_t *type, uint64_t *left)
{
    const RV34DecContext *r = rv34_driver_job(ctx)->r;
    *current = !!r->s.cur_pic.ptr;
    *last = !!r->s.last_pic.ptr;
    *next = !!r->s.next_pic.ptr;
    *type = r->s.pict_type;
    *left = r->mb_num_left;
    return true;
}

bool ff_vive_rv34_driver_header(uint64_t ctx, uint64_t at, uint64_t size, uint64_t active, uint64_t *result,
                                uint64_t *type, uint64_t *start, uint64_t *width, uint64_t *height,
                                uint64_t *q, uint64_t *pts)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    RV34DecContext *r = j->r;
    SliceInfo *si = active ? &r->si : &j->probe;
    init_get_bits(&r->gb, j->packet->data + at, (int)size * 8);
    *result = r->parse_slice_header(r, &r->gb, si);
    *type = si->type;
    *start = si->start;
    *width = si->width;
    *height = si->height;
    *q = si->quant;
    *pts = si->pts;
    return true;
}

bool ff_vive_rv34_driver_note(uint64_t ctx, uint64_t event, uint64_t a, uint64_t b)
{
    AVCodecContext *av = rv34_driver_job(ctx)->av;
    switch (event) {
    case 0: av_log(av, AV_LOG_ERROR, "Slice offset is invalid\n"); break;
    case 1: av_log(av, AV_LOG_ERROR, "First slice header is incorrect\n"); break;
    case 2: av_log(av, AV_LOG_ERROR, "Invalid decoder state: B-frame without reference data.\n"); break;
    case 3: av_log(av, AV_LOG_ERROR, "New frame but still %d MB left.\n", (int)a); break;
    case 4: av_log(av, AV_LOG_WARNING, "Changing dimensions to %dx%d\n", (int)a, (int)b); break;
    case 5: av_log(av, AV_LOG_ERROR, "Incorrect or unknown slice header\n"); break;
    case 6: av_log(av, AV_LOG_ERROR, "Slice type mismatch\n"); break;
    case 7: av_log(av, AV_LOG_ERROR, "Size mismatch\n"); break;
    case 8: av_log(av, AV_LOG_ERROR, "Slice indicates MB offset %d, got %d\n", (int)a, (int)b); break;
    case 9: av_log(av, AV_LOG_INFO, "marking unfinished frame as finished\n"); break;
    case 10: av_log(av, AV_LOG_TRACE, "distance overflow\n"); break;
    }
    return true;
}

bool ff_vive_rv34_driver_start_slice(uint64_t ctx, uint64_t end, uint64_t q, uint64_t left,
                                     uint64_t x, uint64_t y)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->si.end = end;
    r->s.qscale = q;
    r->mb_num_left = left;
    r->mb_skip_run = 0;
    r->s.mb_x = r->s.resync_mb_x = x;
    r->s.mb_y = r->s.resync_mb_y = y;
    r->s.first_slice_line = 1;
    return true;
}

bool ff_vive_rv34_driver_history(uint64_t ctx, uint64_t rotate)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    av_assert0(vive_rv34_history((uint8_t *)r->intra_types_hist, (size_t)r->intra_types_stride * 8, rotate));
    return true;
}

bool ff_vive_rv34_driver_init_block(uint64_t ctx)
{
    ff_init_block_index(&rv34_driver_job(ctx)->r->s);
    return true;
}

bool ff_vive_rv34_driver_stream(uint64_t ctx, uint64_t *skip, uint64_t *bits)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    *skip = r->mb_skip_run;
    *bits = get_bits_left(&r->gb);
    return true;
}

bool ff_vive_rv34_driver_tail(uint64_t ctx, uint64_t width, uint64_t *bits)
{
    GetBitContext *gb = &rv34_driver_job(ctx)->r->gb;
    uint8_t state[24];
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv34_tail(gb->buffer, get_bits_bytesize(gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE,
                              state, sizeof(state), width, bits));
    vive_ff_store_bits(gb, state);
    return true;
}

bool ff_vive_rv34_driver_macroblock(uint64_t ctx, uint64_t inter, uint64_t origin, uint64_t *status)
{
    static int (*const decode[])(RV34DecContext *, int8_t *) = {
        rv34_decode_intra_macroblock, rv34_decode_inter_macroblock
    };
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->s.dest[0] += 16;
    r->s.dest[1] += 8;
    r->s.dest[2] += 8;
    *status = decode[inter](r, r->intra_types + origin);
    return true;
}

bool ff_vive_rv34_driver_position(uint64_t ctx, uint64_t x, uint64_t y)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->s.mb_x = x;
    r->s.mb_y = y;
    return true;
}

bool ff_vive_rv34_driver_after_block(uint64_t ctx, uint64_t left, uint64_t first_line)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->mb_num_left = left;
    r->s.first_slice_line = first_line;
    return true;
}

bool ff_vive_rv34_driver_filter(uint64_t ctx, uint64_t row)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->loop_filter(r, (int)row);
    return true;
}

bool ff_vive_rv34_driver_progress(uint64_t ctx, uint64_t row)
{
#if HAVE_THREADS
    ff_thread_progress_report(&rv34_driver_job(ctx)->r->s.cur_pic.ptr->progress, (int)row);
#endif
    return true;
}

bool ff_vive_rv34_driver_conceal(uint64_t ctx, uint64_t sx, uint64_t sy, uint64_t x,
                                 uint64_t y, uint64_t error)
{
    ff_er_add_slice(&rv34_driver_job(ctx)->r->s.er, (int)sx, (int)sy, (int)x, (int)y, error ? ER_MB_ERROR : ER_MB_END);
    return true;
}
