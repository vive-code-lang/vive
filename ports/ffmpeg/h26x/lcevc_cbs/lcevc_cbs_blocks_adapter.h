/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveLCBSRefs {
    AVBufferRef **buffer;
    void *const *refs;
} FFViveLCBSRefs;

bool ff_vive_lcbs_free_buffer(uint64_t h)
{
    av_buffer_unref(((FFViveLCBSRefs *)(uintptr_t)h)->buffer);
    return true;
}

bool ff_vive_lcbs_unref(uint64_t h, uint64_t i)
{
    av_refstruct_unref(((FFViveLCBSRefs *)(uintptr_t)h)->refs[i]);
    return true;
}

static void lcbs_release(AVBufferRef **buffer, void *const *refs, unsigned count)
{
    FFViveLCBSRefs j = { buffer, refs };
    vive_lcbs_release_refs((uintptr_t)&j, count, !!buffer);
}

static void free_picture_config(AVRefStructOpaque unused, void *object)
{
    LCEVCRawPictureConfig *pc = object;
    void *refs[] = { &pc->gc };
    lcbs_release(NULL, refs, FF_ARRAY_ELEMS(refs));
}

static void free_encoded_data(AVRefStructOpaque unused, void *object)
{
    LCEVCRawEncodedData *slice = object;
    void *refs[] = { &slice->sc, &slice->gc, &slice->pc };
    lcbs_release(&slice->data_ref, refs, FF_ARRAY_ELEMS(refs));
}

static void free_additional_info(AVRefStructOpaque unused, void *object)
{
    LCEVCRawAdditionalInfo *ai = object;
    void *refs[] = { &ai->payload_ref, &ai->sei.payload_ref, &ai->sei.message.payload_ref,
                     &ai->sei.message.extension_data };
    lcbs_release(NULL, refs, FF_ARRAY_ELEMS(refs));
}

int ff_cbs_lcevc_alloc_process_block_payload(LCEVCRawProcessBlock *block,
                                            const LCEVCProcessBlockTypeDescriptor *desc)
{
    static void (*const release[])(AVRefStructOpaque, void *) = {
        NULL, free_picture_config, free_encoded_data, free_additional_info
    };
    uint64_t id;
    av_assert0(block->payload == NULL && block->payload_ref == NULL);
    block->payload_type = desc->payload_type;
    vive_lcbs_finalizer(block->payload_type, &id);
    block->payload_ref = av_refstruct_alloc_ext(desc->payload_size, 0, NULL, release[id]);
    if (!block->payload_ref)
        return AVERROR(ENOMEM);
    block->payload = block->payload_ref;
    return 0;
}

typedef struct FFViveLCBSBlocks {
    CodedBitstreamFragment *frag;
    LCEVCRawProcessBlockList *list;
    LCEVCRawProcessBlock *storage;
    LCEVCRawProcessBlock **iter;
    void *payload, *ref;
    uint32_t type;
} FFViveLCBSBlocks;

static FFViveLCBSBlocks *lcbs_blocks(uint64_t h)
{
    return (FFViveLCBSBlocks *)(uintptr_t)h;
}

bool ff_vive_lcbs_reserve_rows(uint64_t h, uint64_t count)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    j->storage = av_malloc_array(count, sizeof(*j->storage));
    return j->storage != NULL;
}

bool ff_vive_lcbs_copy_rows(uint64_t h, uint64_t to, uint64_t from, uint64_t count)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    memcpy(j->storage + to, j->list->blocks + from, count * sizeof(*j->storage));
    return true;
}

bool ff_vive_lcbs_install_rows(uint64_t h, uint64_t capacity)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    av_free(j->list->blocks);
    j->list->blocks = j->storage;
    j->list->nb_blocks_allocated = capacity;
    return true;
}

bool ff_vive_lcbs_shift_rows(uint64_t h, uint64_t to, uint64_t from, uint64_t count)
{
    LCEVCRawProcessBlock *blocks = lcbs_blocks(h)->list->blocks;
    memmove(blocks + to, blocks + from, count * sizeof(*blocks));
    return true;
}

bool ff_vive_lcbs_clear_row(uint64_t h, uint64_t i)
{
    LCEVCRawProcessBlock *block = &lcbs_blocks(h)->list->blocks[i];
    memset(block, 0, sizeof(*block));
    return true;
}

bool ff_vive_lcbs_count(uint64_t h, uint64_t count)
{
    lcbs_blocks(h)->list->nb_blocks = count;
    return true;
}

static int lcbs_insert_list(FFViveLCBSBlocks *j, int position, uint64_t *effective)
{
    uint64_t status;
    av_assert0(position == -1 || (position >= 0 && position <= j->list->nb_blocks));
    if (!vive_lcbs_insert_row((uintptr_t)j, (int64_t)position, j->list->nb_blocks,
                              j->list->nb_blocks_allocated, AVERROR(ENOMEM), &status, effective))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

int ff_cbs_lcevc_list_add(LCEVCRawProcessBlockList *list, int position)
{
    FFViveLCBSBlocks j = { .list = list };
    uint64_t effective;
    return lcbs_insert_list(&j, position, &effective);
}

bool ff_vive_lcbs_insert(uint64_t h, uint64_t position, uint64_t *status, uint64_t *effective)
{
    *status = lcbs_insert_list(lcbs_blocks(h), (int)(int64_t)position, effective);
    return true;
}

bool ff_vive_lcbs_drop_payload(uint64_t h, uint64_t index)
{
    av_refstruct_unref(&lcbs_blocks(h)->list->blocks[index].payload_ref);
    return true;
}

bool ff_vive_lcbs_drop_extra(uint64_t h, uint64_t index)
{
    av_refstruct_unref(&lcbs_blocks(h)->list->blocks[index].extension_data);
    return true;
}

bool ff_vive_lcbs_free_rows(uint64_t h)
{
    av_free(lcbs_blocks(h)->list->blocks);
    return true;
}

void ff_cbs_lcevc_free_process_block_list(LCEVCRawProcessBlockList *list)
{
    FFViveLCBSBlocks j = { .list = list };
    vive_lcbs_free_list((uintptr_t)&j, list->nb_blocks);
}

bool ff_vive_lcbs_unit(uint64_t h, uint64_t index, uint64_t *kind, uint64_t *has)
{
    CodedBitstreamUnit *unit = &lcbs_blocks(h)->frag->units[index];
    *kind = unit->type;
    *has = unit->content != NULL;
    return true;
}

bool ff_vive_lcbs_list(uint64_t h, uint64_t index, uint64_t *count)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    LCEVCRawNAL *nal = j->frag->units[index].content;
    j->list = &nal->process_block_list;
    *count = j->list->nb_blocks;
    return true;
}

bool ff_vive_lcbs_retain(uint64_t h)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    j->ref = av_refstruct_ref(j->ref);
    return true;
}

bool ff_vive_lcbs_store(uint64_t h, uint64_t index)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    LCEVCRawProcessBlock *b = &j->list->blocks[index];
    b->payload_type = j->type;
    b->payload = j->payload;
    b->payload_ref = j->ref;
    return true;
}

int ff_cbs_lcevc_add_process_block(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                                   int position, uint32_t type, void *data, void *ref)
{
    FFViveLCBSBlocks j = { .frag = frag, .type = type, .payload = data, .ref = ref };
    uint64_t status;
    if (!vive_lcbs_add_block((uintptr_t)&j, frag->nb_units, (int64_t)position, type, !!ref,
                             AVERROR(EINVAL), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool ff_vive_lcbs_block(uint64_t h, uint64_t i, uint64_t *kind, uint64_t *current)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    LCEVCRawProcessBlock *block = &j->list->blocks[i];
    *kind = block->payload_type;
    *current = j->iter && block == *j->iter;
    return true;
}

bool ff_vive_lcbs_yield(uint64_t h, uint64_t index)
{
    FFViveLCBSBlocks *j = lcbs_blocks(h);
    *j->iter = &j->list->blocks[index];
    return true;
}

int ff_cbs_lcevc_find_process_block(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                                    uint32_t type, LCEVCRawProcessBlock **iter)
{
    FFViveLCBSBlocks j = { .frag = frag, .iter = iter };
    uint64_t status;
    if (!vive_lcbs_find_block((uintptr_t)&j, frag->nb_units, type, !!*iter, AVERROR(ENOENT), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

void ff_cbs_lcevc_delete_process_block_type(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag, uint32_t type)
{
    FFViveLCBSBlocks j = { .frag = frag };
    vive_lcbs_delete_blocks((uintptr_t)&j, frag->nb_units, type);
}

static av_cold void cbs_lcevc_flush(CodedBitstreamContext *ctx)
{
    CodedBitstreamLCEVCContext *s = ctx->priv_data;
    void *refs[] = { &s->sc, &s->gc, &s->pc };
    lcbs_release(NULL, refs, FF_ARRAY_ELEMS(refs));
}

static av_cold void cbs_lcevc_close(CodedBitstreamContext *ctx)
{
    CodedBitstreamLCEVCContext *s = ctx->priv_data;
    cbs_lcevc_flush(ctx);
    ff_h2645_packet_uninit(&s->common.read_packet);
}

static void cbs_lcevc_free_nal(AVRefStructOpaque unused, void *object)
{
    ff_cbs_lcevc_free_process_block_list(&((LCEVCRawNAL *)object)->process_block_list);
}
