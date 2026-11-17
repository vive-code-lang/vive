/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveCabacEntry {
    HEVCLocalContext *lc;
    const HEVCPPS *pps;
    const uint8_t *data;
    size_t size;
    int addr;
} FFViveCabacEntry;

static FFViveCabacEntry *ff_vive_entry(uint64_t job)
{
    return (FFViveCabacEntry *)(uintptr_t)job;
}

bool ff_vive_hevc_entry_start(uint64_t job, uint64_t *status)
{
    FFViveCabacEntry *entry = ff_vive_entry(job);
    *status = (int64_t)ff_init_cabac_decoder(&entry->lc->cc, entry->data, entry->size);
    return true;
}

bool ff_vive_hevc_entry_restart(uint64_t job, uint64_t *status)
{
    *status = (int64_t)cabac_reinit(ff_vive_entry(job)->lc);
    return true;
}

bool ff_vive_hevc_entry_end(uint64_t job)
{
    ff_vive_terminate(&ff_vive_entry(job)->lc->cc);
    return true;
}

bool ff_vive_hevc_entry_tile(uint64_t job, uint64_t *changed)
{
    FFViveCabacEntry *entry = ff_vive_entry(job);
    const int *ids = entry->pps->tile_id;
    *changed = ids[entry->addr] != ids[entry->addr - 1];
    return true;
}

bool ff_vive_hevc_entry_initial(uint64_t job)
{
    HEVCLocalContext *lc = ff_vive_entry(job)->lc;
    cabac_init_state(lc, lc->parent);
    return true;
}

bool ff_vive_hevc_entry_restore(uint64_t job)
{
    FFViveCabacEntry *entry = ff_vive_entry(job);
    load_states(entry->lc, entry->pps->sps);
    return true;
}
