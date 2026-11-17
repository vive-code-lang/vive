/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_VVC_THREADS_LOCAL
#include VIVE_VVC_THREADS_LOCAL
#else
#include <vive_vvc_threads.h>
#endif

bool ff_vtg_zero_graph(uint64_t h)
{
    VVCFrameThread *ft = (void *)(uintptr_t)h;
    memset(ft->stage_inputs, 0, sizeof(ft->stage_inputs));
    return true;
}
bool ff_vtg_start_at(uint64_t h, uint64_t stage, uint64_t offset)
{
    ((VVCFrameThread *)(uintptr_t)h)->stage_offsets[stage] = offset;
    return true;
}
bool ff_vtg_register_edge(uint64_t h, uint64_t stage)
{
    ((VVCFrameThread *)(uintptr_t)h)->stage_inputs[stage]++;
    return true;
}
bool ff_vtg_range(uint64_t h, uint64_t stage, uint64_t *start, uint64_t *end)
{
    const VVCFrameThread *ft = (const void *)(uintptr_t)h;
    *start = ft->stage_offsets[stage];
    *end = ft->stage_offsets[stage + 1];
    return true;
}
bool ff_vtg_shape(uint64_t h, uint64_t *width, uint64_t *height)
{
    const VVCFrameThread *ft = (const void *)(uintptr_t)h;
    *width = ft->ctu_width;
    *height = ft->ctu_height;
    return true;
}
bool ff_vtg_task(uint64_t h, uint64_t i, uint64_t *out)
{
    *out = (uintptr_t)&((VVCFrameThread *)(uintptr_t)h)->tasks[i];
    return true;
}
bool ff_vtg_increment(uint64_t h, uint64_t stage, uint64_t *score)
{
    VVCTask *t = (void *)(uintptr_t)h;
    *score = (uint8_t)(atomic_fetch_add(&t->score[stage], 1) + 1);
    return true;
}
bool ff_vtg_load(uint64_t h, uint64_t stage, uint64_t *score)
{
    *score = atomic_load(&((VVCTask *)(uintptr_t)h)->score[stage]);
    return true;
}
bool ff_vtg_location(uint64_t h, uint64_t *fc, uint64_t *x, uint64_t *y, uint64_t *rs)
{
    const VVCTask *t = (const void *)(uintptr_t)h;
    *fc = (uintptr_t)t->fc;
    *x = t->rx;
    *y = t->ry;
    *rs = t->rs;
    return true;
}
bool ff_vtg_tile_row(uint64_t h, uint64_t y, uint64_t *start)
{
    *start = ((const VVCFrameContext *)(uintptr_t)h)->ps.pps->ctb_to_row_bd[y];
    return true;
}
bool ff_vtg_row_info(uint64_t h, uint64_t *width, uint64_t *sync)
{
    const VVCFrameContext *fc = (const void *)(uintptr_t)h;
    *width = fc->ft->ctu_width;
    *sync = fc->ps.sps->r->sps_entropy_coding_sync_enabled_flag;
    return true;
}
bool ff_vtg_slice_id(uint64_t h, uint64_t i, uint64_t *id)
{
    *id = ((const VVCFrameContext *)(uintptr_t)h)->tab.slice_idx[i];
    return true;
}
bool ff_vtg_inter_target(uint64_t h, uint64_t *out)
{
    *out = atomic_load(&((VVCTask *)(uintptr_t)h)->target_inter_score);
    return true;
}
bool ff_vtg_fixed_target(uint64_t h, uint64_t stage, uint64_t *out)
{
    *out = ((const VVCTask *)(uintptr_t)h)->fc->ft->stage_inputs[stage];
    return true;
}
bool ff_vtg_invariant(uint64_t score, uint64_t target)
{
    av_assert0(score <= target);
    return true;
}
bool ff_vtg_submit(uint64_t exec, uint64_t h, uint64_t stage, uint64_t priority)
{
    VVCTask *t = (void *)(uintptr_t)h;
    VVCContext *s = (void *)(uintptr_t)exec;
    av_assert0(s && stage == t->stage);
    atomic_fetch_add(&t->fc->ft->nb_scheduled_tasks, 1);
    t->u.task.priority = priority;
    ff_executor_execute(s->executor, &t->u.task);
    return true;
}

static const char *const vt_stage_name[] = {"INIT", "P", "B", "I", "R", "L", "V", "H", "S", "A"};
static VVCContext *vt_ctx(uint64_t p) { return (VVCContext *)(uintptr_t)p; }
static VVCFrameContext *vt_frame(uint64_t p) { return (VVCFrameContext *)(uintptr_t)p; }
static VVCFrameThread *vt_grid(uint64_t p) { return (VVCFrameThread *)(uintptr_t)p; }
static VVCTask *vt_task(uint64_t p) { return (VVCTask *)(uintptr_t)p; }
static ProgressListener *vt_listener(uint64_t p) { return (ProgressListener *)(uintptr_t)p; }
static VVCLocalContext *vt_local(uint64_t p) { return (VVCLocalContext *)(uintptr_t)p; }
static SliceContext *vt_slice(uint64_t p) { return (SliceContext *)(uintptr_t)p; }
static EntryPoint *vt_entry(uint64_t p) { return (EntryPoint *)(uintptr_t)p; }

static atomic_int *vt_counter(VVCFrameThread *g, unsigned listeners)
{
    return listeners ? &g->nb_scheduled_listeners : &g->nb_scheduled_tasks;
}
static void vt_signal(VVCProgressListener *listener)
{
    av_assert0(vive_vvc_thread_signal((uintptr_t)listener));
}
static void vt_error_cas(atomic_int *slot, int code)
{
#ifdef COMPAT_ATOMICS_WIN32_STDATOMIC_H
    intptr_t zero = 0;
#else
    int zero = 0;
#endif
    atomic_compare_exchange_strong(slot, &zero, code);
}

static void schedule_inter(VVCContext *, VVCFrameContext *, const SliceContext *, VVCTask *, int);
static av_unused void vt_reference_wait(VVCContext *ctx, VVCTask *t, VVCFrame *ref,
                                        unsigned list, unsigned index, int row)
{
    av_assert0(vive_vvc_thread_listen((uintptr_t)ctx, (uintptr_t)t, (uintptr_t)ref,
                                      (uintptr_t)&t->listener[list][index], VVC_PROGRESS_PIXEL, (uint32_t)row));
}
static av_unused void add_progress_listener(VVCFrame *ref, ProgressListener *l, VVCTask *t,
                                            VVCContext *ctx, const VVCProgress kind, const int y)
{
    av_assert0(vive_vvc_thread_listen((uintptr_t)ctx, (uintptr_t)t, (uintptr_t)ref, (uintptr_t)l, kind, (uint32_t)y));
}
bool ff_vth_frame_thread(uint64_t fc, uint64_t *ft)
{
    *ft = (uintptr_t)vt_frame(fc)->ft;
    return true;
}
bool ff_vth_grid(uint64_t fc, uint64_t *ft, uint64_t *w, uint64_t *h, uint64_t *size)
{
    VVCFrameThread *grid = vt_frame(fc)->ft;
    *ft = (uintptr_t)grid;
    *w = grid->ctu_width;
    *h = grid->ctu_height;
    *size = grid->ctu_size;
    return true;
}
bool ff_vth_picture_grid(uint64_t fc, uint64_t *w, uint64_t *h, uint64_t *n, uint64_t *size)
{
    const VVCFrameContext *f = vt_frame(fc);
    *w = f->ps.pps->ctb_width;
    *h = f->ps.pps->ctb_height;
    *n = f->ps.pps->ctb_count;
    *size = f->ps.sps->ctb_size_y;
    return true;
}
bool ff_vth_col_boundary(uint64_t fc, uint64_t x, uint64_t *start)
{
    *start = vt_frame(fc)->ps.pps->ctb_to_col_bd[x];
    return true;
}
bool ff_vth_decrement_pending(uint64_t ft, uint64_t kind, uint64_t *old)
{
    *old = atomic_fetch_sub(vt_counter(vt_grid(ft), kind), 1);
    return true;
}
bool ff_vth_pending_count(uint64_t ft, uint64_t kind, uint64_t *n)
{
    *n = atomic_load(vt_counter(vt_grid(ft), kind));
    return true;
}
bool ff_vth_lock_grid(uint64_t ft)
{
    ff_mutex_lock(&vt_grid(ft)->lock);
    return true;
}
bool ff_vth_unlock_grid(uint64_t ft)
{
    ff_mutex_unlock(&vt_grid(ft)->lock);
    return true;
}
bool ff_vth_signal_grid(uint64_t ft)
{
    ff_cond_signal(&vt_grid(ft)->cond);
    return true;
}
bool ff_vth_wait_grid(uint64_t ft)
{
    VVCFrameThread *g = vt_grid(ft);
    ff_cond_wait(&g->cond, &g->lock);
    return true;
}
bool ff_vth_listener_owner(uint64_t l, uint64_t *ctx, uint64_t *t, uint64_t *kind)
{
    const ProgressListener *p = vt_listener(l);
    *ctx = (uintptr_t)p->s;
    *t = (uintptr_t)p->task;
    *kind = p->l.vp;
    return true;
}
bool ff_vth_increment_listeners(uint64_t ft)
{
    atomic_fetch_add(&vt_grid(ft)->nb_scheduled_listeners, 1);
    return true;
}
bool ff_vth_set_listener(uint64_t l, uint64_t ctx, uint64_t t, uint64_t kind, uint64_t y)
{
    ProgressListener *p = vt_listener(l);
    p->task = vt_task(t);
    p->s = vt_ctx(ctx);
    p->l.vp = kind;
    p->l.y = y;
    p->l.progress_done = vt_signal;
    return true;
}
bool ff_vth_increment_inter(uint64_t t)
{
    atomic_fetch_add(&vt_task(t)->target_inter_score, 1);
    return true;
}
bool ff_vth_register_listener(uint64_t ref, uint64_t l)
{
    ff_vvc_add_progress_listener((VVCFrame *)(uintptr_t)ref, &vt_listener(l)->l);
    return true;
}
bool ff_vth_mv_flags(uint64_t fc, uint64_t *temporal, uint64_t *sub)
{
    const VVCFrameContext *f = vt_frame(fc);
    *temporal = f->ps.ph.r->ph_temporal_mvp_enabled_flag;
    *sub = f->ps.sps->r->sps_sbtmvp_enabled_flag;
    return true;
}
bool ff_vth_collocated_ref(uint64_t fc, uint64_t *ref)
{
    *ref = (uintptr_t)vt_frame(fc)->ref->collocated_ref;
    return true;
}
bool ff_vth_ctu_shift(uint64_t fc, uint64_t *shift)
{
    *shift = vt_frame(fc)->ps.sps->ctb_log2_size_y;
    return true;
}
bool ff_vth_motion_listener(uint64_t t, uint64_t *l)
{
    *l = (uintptr_t)&vt_task(t)->col_listener;
    return true;
}
bool ff_vth_slice_count(uint64_t fc, uint64_t *n)
{
    *n = vt_frame(fc)->nb_slices;
    return true;
}
bool ff_vth_slice_at(uint64_t fc, uint64_t i, uint64_t *sc)
{
    *sc = (uintptr_t)vt_frame(fc)->slices[i];
    return true;
}
bool ff_vth_entry_count(uint64_t sc, uint64_t *n)
{
    *n = vt_slice(sc)->nb_eps;
    return true;
}
bool ff_vth_entry_at(uint64_t sc, uint64_t i, uint64_t *ep)
{
    *ep = (uintptr_t)(vt_slice(sc)->eps + i);
    return true;
}
bool ff_vth_entry_index(uint64_t sc, uint64_t ep, uint64_t *i)
{
    *i = vt_entry(ep) - vt_slice(sc)->eps;
    return true;
}
bool ff_vth_entry_range(uint64_t ep, uint64_t *start, uint64_t *end)
{
    *start = vt_entry(ep)->ctu_start;
    *end = vt_entry(ep)->ctu_end;
    return true;
}
bool ff_vth_slice_address(uint64_t sc, uint64_t k, uint64_t *rs)
{
    *rs = vt_slice(sc)->sh.ctb_addr_in_curr_slice[k];
    return true;
}
bool ff_vth_task_slice(uint64_t t, uint64_t *sc)
{
    *sc = (uintptr_t)vt_task(t)->sc;
    return true;
}
bool ff_vth_set_parse(uint64_t t, uint64_t sc, uint64_t ep, uint64_t k)
{
    VVCTask *task = vt_task(t);
    task->sc = vt_slice(sc);
    task->ep = vt_entry(ep);
    task->ctu_idx = k;
    return true;
}
bool ff_vth_parse_location(uint64_t t, uint64_t *ep, uint64_t *index)
{
    const VVCTask *task = vt_task(t);
    *ep = (uintptr_t)task->ep;
    *index = task->ctu_idx;
    return true;
}
bool ff_vth_copy_entropy(uint64_t next, uint64_t ep)
{
    EntryPoint *to = vt_entry(next), *from = vt_entry(ep);
    memcpy(to->cabac_state, from->cabac_state, sizeof(to->cabac_state));
    memcpy(to->pp, from->pp, sizeof(to->pp));
    return true;
}
bool ff_vth_init_rice(uint64_t fc, uint64_t ep)
{
    const VVCSPS *sps = vt_frame(fc)->ps.sps;
    ff_vvc_ep_init_stat_coeff(vt_entry(ep), sps->bit_depth, sps->r->sps_persistent_rice_adaptation_enabled_flag);
    return true;
}
bool ff_vth_increment_col(uint64_t ft, uint64_t y, uint64_t kind, uint64_t *old)
{
    *old = atomic_fetch_add(&vt_grid(ft)->rows[y].col_progress[kind], 1);
    return true;
}
bool ff_vth_row_progress(uint64_t ft, uint64_t kind, uint64_t *y)
{
    *y = vt_grid(ft)->row_progress[kind];
    return true;
}
bool ff_vth_col_progress(uint64_t ft, uint64_t y, uint64_t kind, uint64_t *n)
{
    *n = atomic_load(&vt_grid(ft)->rows[y].col_progress[kind]);
    return true;
}
bool ff_vth_publish_row(uint64_t ft, uint64_t kind, uint64_t y)
{
    vt_grid(ft)->row_progress[kind] = y;
    return true;
}
bool ff_vth_report_progress(uint64_t fc, uint64_t kind, uint64_t row)
{
    ff_vvc_report_progress(vt_frame(fc)->ref, kind, row);
    return true;
}
bool ff_vth_init_picture(uint64_t fc, uint64_t *rc)
{
    *rc = (uint32_t)ff_vvc_per_frame_init(vt_frame(fc));
    return true;
}
bool ff_vth_set_local_entry(uint64_t lc, uint64_t ep)
{
    vt_local(lc)->ep = vt_entry(ep);
    return true;
}
bool ff_vth_coding_tree(uint64_t lc, uint64_t index, uint64_t rs, uint64_t x, uint64_t y, uint64_t *rc)
{
    *rc = (uint32_t)ff_vvc_coding_tree_unit(vt_local(lc), index, rs, x, y);
    return true;
}
bool ff_vth_has_dmvr(uint64_t fc, uint64_t rs, uint64_t *yes)
{
    *yes = vt_frame(fc)->tab.ctus[rs].has_dmvr;
    return true;
}
bool ff_vth_deblock_disabled(uint64_t lc, uint64_t *yes)
{
    *yes = vt_local(lc)->sc->sh.r->sh_deblocking_filter_disabled_flag;
    return true;
}
bool ff_vth_boundary_strength(uint64_t lc, uint64_t x, uint64_t y, uint64_t rs)
{
    ff_vvc_deblock_bs(vt_local(lc), x, y, rs);
    return true;
}
bool ff_vth_predict_inter(uint64_t lc, uint64_t rs, uint64_t *rc)
{
    *rc = (uint32_t)ff_vvc_predict_inter(vt_local(lc), rs);
    return true;
}
bool ff_vth_reconstruct(uint64_t lc, uint64_t rs, uint64_t x, uint64_t y, uint64_t *rc)
{
    *rc = (uint32_t)ff_vvc_reconstruct(vt_local(lc), rs, x, y);
    return true;
}
bool ff_vth_lmcs(uint64_t lc, uint64_t x, uint64_t y)
{
    ff_vvc_lmcs_filter(vt_local(lc), x, y);
    return true;
}
bool ff_vth_decode_neighbors(uint64_t lc, uint64_t x, uint64_t y, uint64_t rx, uint64_t ry, uint64_t rs)
{
    ff_vvc_decode_neighbour(vt_local(lc), x, y, rx, ry, rs);
    return true;
}
bool ff_vth_deblock_vertical(uint64_t lc, uint64_t x, uint64_t y, uint64_t rs)
{
    ff_vvc_deblock_vertical(vt_local(lc), x, y, rs);
    return true;
}
bool ff_vth_deblock_horizontal(uint64_t lc, uint64_t x, uint64_t y, uint64_t rs)
{
    ff_vvc_deblock_horizontal(vt_local(lc), x, y, rs);
    return true;
}
bool ff_vth_sao_enabled(uint64_t fc, uint64_t *yes)
{
    *yes = vt_frame(fc)->ps.sps->r->sps_sao_enabled_flag;
    return true;
}
bool ff_vth_alf_enabled(uint64_t fc, uint64_t *yes)
{
    *yes = vt_frame(fc)->ps.sps->r->sps_alf_enabled_flag;
    return true;
}
bool ff_vth_copy_sao(uint64_t lc, uint64_t x, uint64_t y, uint64_t last)
{
    ff_vvc_sao_copy_ctb_to_hv(vt_local(lc), x, y, last);
    return true;
}
bool ff_vth_filter_sao(uint64_t lc, uint64_t x, uint64_t y)
{
    ff_vvc_sao_filter(vt_local(lc), x, y);
    return true;
}
bool ff_vth_copy_alf(uint64_t lc, uint64_t x, uint64_t y)
{
    ff_vvc_alf_copy_ctu_to_hv(vt_local(lc), x, y);
    return true;
}
bool ff_vth_filter_alf(uint64_t lc, uint64_t x, uint64_t y)
{
    ff_vvc_alf_filter(vt_local(lc), x, y);
    return true;
}
bool ff_vth_set_local_frame(uint64_t lc, uint64_t fc)
{
    vt_local(lc)->fc = vt_frame(fc);
    return true;
}
bool ff_vth_set_local_slice(uint64_t lc, uint64_t sc)
{
    vt_local(lc)->sc = vt_slice(sc);
    return true;
}
bool ff_vth_task_stage(uint64_t t, uint64_t *stage)
{
    *stage = vt_task(t)->stage;
    return true;
}
bool ff_vth_set_stage(uint64_t t, uint64_t stage)
{
    vt_task(t)->stage = stage;
    return true;
}
bool ff_vth_debug_stage(uint64_t ctx, uint64_t t, uint64_t stage)
{
    const VVCTask *task = vt_task(t);
    ff_dlog(vt_ctx(ctx)->avctx, "frame %5d, %s(%3d, %3d)\r\n", (int)task->fc->decode_order, vt_stage_name[stage], task->rx, task->ry);
    return true;
}
bool ff_vth_graph_error(uint64_t ft, uint64_t *rc)
{
    *rc = (uint32_t)atomic_load(&vt_grid(ft)->ret);
    return true;
}
bool ff_vth_set_first_error(uint64_t ft, uint64_t rc)
{
    vt_error_cas(&vt_grid(ft)->ret, (int32_t)rc);
    return true;
}
bool ff_vth_log_error(uint64_t ctx, uint64_t t, uint64_t stage, uint64_t rc)
{
    const VVCTask *task = vt_task(t);
    av_log(vt_ctx(ctx)->avctx, AV_LOG_ERROR, "frame %5d, %s(%3d, %3d) failed with %d\r\n", (int)task->fc->decode_order, vt_stage_name[stage], task->rx, task->ry, (int32_t)rc);
    return true;
}
bool ff_vth_destroy_mutex(uint64_t ft)
{
    ff_mutex_destroy(&vt_grid(ft)->lock);
    return true;
}
bool ff_vth_destroy_cond(uint64_t ft)
{
    ff_cond_destroy(&vt_grid(ft)->cond);
    return true;
}
bool ff_vth_free_storage(uint64_t ft)
{
    VVCFrameThread *g = vt_grid(ft);
    av_freep(&g->rows);
    av_freep(&g->tasks);
    av_free(g);
    return true;
}
bool ff_vth_alloc_graph(uint64_t *ft)
{
    *ft = (uintptr_t)av_calloc(1, sizeof(VVCFrameThread));
    return true;
}
bool ff_vth_set_grid(uint64_t ft, uint64_t w, uint64_t h, uint64_t count, uint64_t size)
{
    VVCFrameThread *g = vt_grid(ft);
    g->ctu_width = w;
    g->ctu_height = h;
    g->ctu_count = count;
    g->ctu_size = size;
    return true;
}
bool ff_vth_alloc_rows(uint64_t ft, uint64_t n, uint64_t *ok)
{
    VVCFrameThread *g = vt_grid(ft);
    g->rows = av_calloc(n, sizeof(*g->rows));
    *ok = g->rows != NULL;
    return true;
}
bool ff_vth_alloc_tasks(uint64_t ft, uint64_t n, uint64_t *ok)
{
    VVCFrameThread *g = vt_grid(ft);
    g->tasks = av_malloc(n * sizeof(*g->tasks));
    *ok = g->tasks != NULL;
    return true;
}
bool ff_vth_create_cond(uint64_t ft, uint64_t *rc)
{
    *rc = ff_cond_init(&vt_grid(ft)->cond, NULL);
    return true;
}
bool ff_vth_create_mutex(uint64_t ft, uint64_t *rc)
{
    *rc = ff_mutex_init(&vt_grid(ft)->lock, NULL);
    return true;
}
bool ff_vth_set_frame_thread(uint64_t fc, uint64_t ft)
{
    vt_frame(fc)->ft = vt_grid(ft);
    return true;
}
bool ff_vth_reset_error(uint64_t ft)
{
    atomic_store(&vt_grid(ft)->ret, 0);
    return true;
}
bool ff_vth_reset_row(uint64_t ft, uint64_t y)
{
    VVCRowThread *row = vt_grid(ft)->rows + y;
    memset(row->col_progress, 0, sizeof(row->col_progress));
    return true;
}
bool ff_vth_init_task(uint64_t t, uint64_t fc, uint64_t stage, uint64_t x, uint64_t y, uint64_t rs)
{
    VVCTask *task = vt_task(t);
    memset(task, 0, sizeof(*task));
    task->fc = vt_frame(fc);
    task->stage = stage;
    task->rx = x;
    task->ry = y;
    task->rs = rs;
    return true;
}
bool ff_vth_reset_score(uint64_t t, uint64_t stage)
{
    atomic_store(&vt_task(t)->score[stage], 0);
    return true;
}
bool ff_vth_reset_inter(uint64_t t)
{
    atomic_store(&vt_task(t)->target_inter_score, 0);
    return true;
}
bool ff_vth_reset_progress(uint64_t ft)
{
    VVCFrameThread *g = vt_grid(ft);
    memset(g->row_progress, 0, sizeof(g->row_progress));
    return true;
}
bool ff_vth_task_count(uint64_t ft, uint64_t *n)
{
    *n = vt_grid(ft)->ctu_count;
    return true;
}
bool ff_vth_log_unassigned(uint64_t ctx, uint64_t fc, uint64_t t)
{
    const VVCTask *task = vt_task(t);
    av_log(vt_ctx(ctx)->avctx, AV_LOG_ERROR, "frame %5d, CTU(%d, %d) not belong to any slice\r\n", (int)vt_frame(fc)->decode_order, task->rx, task->ry);
    return true;
}
bool ff_vth_finish_picture(uint64_t fc)
{
    ff_vvc_report_frame_finished(vt_frame(fc)->ref);
    return true;
}
bool ff_vth_debug_finished(uint64_t ctx, uint64_t fc)
{
    ff_dlog(vt_ctx(ctx)->avctx, "frame %5d done\r\n", (int)vt_frame(fc)->decode_order);
    return true;
}
bool ff_vth_schedule_reference_rows(uint64_t ctx, uint64_t fc, uint64_t sc, uint64_t t, uint64_t rs)
{
    schedule_inter(vt_ctx(ctx), vt_frame(fc), vt_slice(sc), vt_task(t), (int)rs);
    return true;
}

static int vt_run(FFTask *task, void *local, void *ctx)
{
    av_assert0(vive_vvc_thread_run((uintptr_t)ctx, (uintptr_t)local, (uintptr_t)task));
    return 0;
}
av_cold FFExecutor *ff_vvc_executor_alloc(VVCContext *s, const int count)
{
    const FFTaskCallbacks callbacks = { s, sizeof(VVCLocalContext), 3, vt_run };
    return ff_executor_alloc(&callbacks, count);
}
av_cold void ff_vvc_executor_free(FFExecutor **executor)
{
    ff_executor_free(executor);
}
void ff_vvc_frame_thread_free(VVCFrameContext *fc)
{
    av_assert0(vive_vvc_thread_free((uintptr_t)fc));
}
int ff_vvc_frame_thread_init(VVCFrameContext *fc)
{
    uint64_t rc;
    av_assert0(vive_vvc_thread_init((uintptr_t)fc, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
int ff_vvc_frame_submit(VVCContext *ctx, VVCFrameContext *fc)
{
    uint64_t rc;
    av_assert0(vive_vvc_thread_submit((uintptr_t)ctx, (uintptr_t)fc, (uint32_t)AVERROR_INVALIDDATA, &rc));
    return (int32_t)rc;
}
int ff_vvc_frame_wait(VVCContext *ctx, VVCFrameContext *fc)
{
    uint64_t rc;
    av_assert0(vive_vvc_thread_wait((uintptr_t)ctx, (uintptr_t)fc, &rc));
    return (int32_t)rc;
}
