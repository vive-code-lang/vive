/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_f_dimensions(uint64_t f, uint64_t *format, uint64_t *width, uint64_t *height,
                          uint64_t *samples, uint64_t *channels)
{
    const AVFrame *p = frame_ptr(f);
    *format = frame_status(p->format); *width = frame_status(p->width); *height = frame_status(p->height);
    *samples = frame_status(p->nb_samples); *channels = frame_status(p->ch_layout.nb_channels);
    return true;
}
bool ff_vive_f_valid_layout(uint64_t f, uint64_t *valid)
{
    *valid = av_channel_layout_check(&frame_ptr(f)->ch_layout);
    return true;
}
bool ff_vive_f_planar(uint64_t f, uint64_t *planar)
{
    *planar = av_sample_fmt_is_planar(frame_ptr(f)->format);
    return true;
}
bool ff_vive_f_pixel_descriptor(uint64_t f, uint64_t *present)
{
    *present = av_pix_fmt_desc_get(frame_ptr(f)->format) != NULL;
    return true;
}
bool ff_vive_f_video_check(uint64_t f, uint64_t *code)
{
    const AVFrame *p = frame_ptr(f);
    *code = frame_status(av_image_check_size(p->width, p->height, 0, NULL));
    return true;
}
bool ff_vive_f_line(uint64_t f, uint64_t i, uint64_t *line)
{
    *line = frame_status(frame_ptr(f)->linesize[i]);
    return true;
}
bool ff_vive_f_set_line(uint64_t f, uint64_t i, uint64_t line)
{
    frame_ptr(f)->linesize[i] = (int)line;
    return true;
}
bool ff_vive_f_lines_for_width(uint64_t f, uint64_t width, uint64_t *code)
{
    AVFrame *p = frame_ptr(f);
    *code = frame_status(av_image_fill_linesizes(p->linesize, p->format, (int)width));
    return true;
}
bool ff_vive_f_plane_sizes(uint64_t f, uint64_t height, uint64_t *code, uint64_t *a,
                           uint64_t *b, uint64_t *c, uint64_t *d)
{
    AVFrame *p = frame_ptr(f);
    ptrdiff_t lines[] = {p->linesize[0], p->linesize[1], p->linesize[2], p->linesize[3]};
    size_t sizes[4] = {0};
    *code = frame_status(av_image_fill_plane_sizes(sizes, p->format, (int)height, lines));
    *a=sizes[0]; *b=sizes[1]; *c=sizes[2]; *d=sizes[3];
    return true;
}
bool ff_vive_f_fill_pointers(uint64_t f, uint64_t height, uint64_t *code)
{
    AVFrame *p = frame_ptr(f);
    *code = frame_status(av_image_fill_pointers(p->data, p->format, (int)height, p->buf[0]->data, p->linesize));
    return true;
}
bool ff_vive_f_data_at(uint64_t f, uint64_t i, uint64_t *address)
{
    *address = (uintptr_t)frame_ptr(f)->data[i];
    return true;
}
bool ff_vive_f_set_data(uint64_t f, uint64_t i, uint64_t address)
{
    frame_ptr(f)->data[i] = (uint8_t *)(uintptr_t)address;
    return true;
}
bool ff_vive_f_audio_size(uint64_t f, uint64_t align, uint64_t *code)
{
    AVFrame *p = frame_ptr(f);
    *code = frame_status(av_samples_get_buffer_size(p->linesize, p->ch_layout.nb_channels, p->nb_samples, p->format, (int)align));
    return true;
}
bool ff_vive_f_allocate_views(uint64_t f, uint64_t planes, uint64_t *present)
{
    AVFrame *p = frame_ptr(f);
    p->extended_data = av_calloc(planes, sizeof(*p->extended_data));
    *present = p->extended_data != NULL;
    return true;
}
bool ff_vive_f_allocate_refs(uint64_t f, uint64_t count, uint64_t *present)
{
    AVFrame *p = frame_ptr(f);
    p->extended_buf = av_calloc(count, sizeof(*p->extended_buf));
    *present = p->extended_buf != NULL;
    return true;
}
bool ff_vive_f_set_extra_count(uint64_t f, uint64_t count)
{
    frame_ptr(f)->nb_extended_buf = count;
    return true;
}
bool ff_vive_f_discard_tables(uint64_t f)
{
    av_freep(&frame_ptr(f)->extended_data);
    av_freep(&frame_ptr(f)->extended_buf);
    return true;
}
bool ff_vive_f_allocate_plane(uint64_t f, uint64_t i, uint64_t size, uint64_t *address)
{
    AVFrame *p = frame_ptr(f);
    AVBufferRef **slot = i < AV_NUM_DATA_POINTERS ? &p->buf[i] : &p->extended_buf[i-AV_NUM_DATA_POINTERS];
    *slot = av_buffer_alloc(size);
    if (!*slot) return false;
    *address = (uintptr_t)(*slot)->data;
    return true;
}
bool ff_vive_f_publish_audio_plane(uint64_t f, uint64_t i, uint64_t address)
{
    AVFrame *p = frame_ptr(f);
    p->extended_data[i] = (uint8_t *)(uintptr_t)address;
    if (i < AV_NUM_DATA_POINTERS) p->data[i] = p->extended_data[i];
    return true;
}
bool ff_vive_f_discard(uint64_t f)
{
    av_frame_unref(frame_ptr(f));
    return true;
}
int av_frame_get_buffer(AVFrame *f, int align)
{
    const unsigned native = HAVE_SIMD_ALIGN_64 ? 64 : 32;
    uint64_t resolved, status;
    av_assert0(vive_frame_alignment(frame_status(align), native, &resolved));
    av_assert0(vive_frame_storage((uintptr_t)f, frame_status(align), resolved, native, AV_NUM_DATA_POINTERS, SIZE_MAX, &status));
    return (int)(int64_t)status;
}
