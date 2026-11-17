/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_probe_program_at(uint64_t file, uint64_t i, uint64_t *p)
{ *p=(uintptr_t)((InputFile *)(uintptr_t)file)->fmt_ctx->programs[i]; return true; }

bool ff_vive_probe_program_info(uint64_t handle, uint64_t *id, uint64_t *num, uint64_t *n, uint64_t *pmt,
                                uint64_t *pcr, uint64_t *tags)
{
    const AVProgram *p=(const AVProgram *)(uintptr_t)handle;
    *id=(int64_t)p->id; *num=(int64_t)p->program_num; *n=p->nb_stream_indexes;
    *pmt=(int64_t)p->pmt_pid; *pcr=(int64_t)p->pcr_pid; *tags=(uintptr_t)p->metadata;
    return true;
}
bool ff_vive_probe_member_index(uint64_t handle, uint64_t kind, uint64_t i, uint64_t *index)
{
    *index=kind==IN_PROGRAM ? ((const AVProgram *)(uintptr_t)handle)->stream_index[i] :
                              ((const AVStreamGroup *)(uintptr_t)handle)->streams[i]->index;
    return true;
}
bool ff_vive_probe_selected_stream(uint64_t index, uint64_t *selected)
{ *selected=selected_streams[index]; return true; }

bool ff_vive_probe_member_stream(uint64_t out, uint64_t file, uint64_t kind, uint64_t index, uint64_t *status)
{
    InputFile *input=(InputFile *)(uintptr_t)file;
    *status=(int64_t)show_stream(ff_vive_field_context(out),input->fmt_ctx,index,&input->streams[index],kind);
    return true;
}
