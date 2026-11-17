/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_probe_group_at(uint64_t file, uint64_t i, uint64_t *group)
{ *group=(uintptr_t)((InputFile *)(uintptr_t)file)->fmt_ctx->stream_groups[i]; return true; }

bool ff_vive_probe_group_info(uint64_t handle, uint64_t *index, uint64_t *id, uint64_t *count,
                              uint64_t *kind, uint64_t *disposition, uint64_t *dict)
{
    const AVStreamGroup *g=(const AVStreamGroup *)(uintptr_t)handle;
    *index=g->index; *id=g->id; *count=g->nb_streams; *kind=g->type;
    *disposition=g->disposition; *dict=(uintptr_t)g->metadata;
    return true;
}
bool ff_vive_probe_group_name(uint64_t kind, uint64_t *name)
{ *name=(uintptr_t)avformat_stream_group_name((enum AVStreamGroupParamsType)kind); return true; }

bool ff_vive_probe_group_components(uint64_t out, uint64_t group)
{ print_stream_group_params(ff_vive_field_context(out),(AVStreamGroup *)(uintptr_t)group); return true; }

bool ff_vive_probe_group_disposition(uint64_t out, uint64_t flags, uint64_t section)
{ print_dispositions(ff_vive_field_context(out), flags, section); return true; }
