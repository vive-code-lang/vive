/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Native resource accessors from FFmpeg 8.1.1, Michael Niedermayer. */

bool ff_vive_swc_drop_hw(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_refstruct_unref(&c->hw_priv);
    return true;
}

bool ff_vive_swc_drop_graph(uint64_t ctx, uint64_t i)
{
    SwsInternal *c = swc_internal(ctx);
    ff_sws_graph_free(&c->graph[i]);
    return true;
}

bool ff_vive_swc_drop_scheduler(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_freep(&c->slice_ctx);
    av_freep(&c->slice_err);

    avpriv_slicethread_free(&c->slicethread);
    return true;
}

bool ff_vive_swc_drop_dither(uint64_t ctx, uint64_t i)
{
    SwsInternal *c = swc_internal(ctx);
    av_freep(&c->dither_error[i]);
    return true;
}

bool ff_vive_swc_drop_frames(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_frame_free(&c->frame_src);
    av_frame_free(&c->frame_dst);

    av_freep(&c->src_ranges.ranges);
    return true;
}

bool ff_vive_swc_drop_coefficients(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_freep(&c->vLumFilter);
    av_freep(&c->vChrFilter);
    av_freep(&c->hLumFilter);
    av_freep(&c->hChrFilter);
#if HAVE_ALTIVEC
    ff_sws_free_altivec_bufs(c);
#endif

    av_freep(&c->vLumFilterPos);
    av_freep(&c->vChrFilterPos);
    av_freep(&c->hLumFilterPos);
    av_freep(&c->hChrFilterPos);
    return true;
}

bool ff_vive_swc_drop_machine_code(uint64_t ctx)
{
#if HAVE_MMX_INLINE
    SwsInternal *c = swc_internal(ctx);
#if USE_MMAP
    if (c->lumMmxextFilterCode)
        munmap(c->lumMmxextFilterCode, c->lumMmxextFilterCodeSize);
    if (c->chrMmxextFilterCode)
        munmap(c->chrMmxextFilterCode, c->chrMmxextFilterCodeSize);
#elif HAVE_VIRTUALALLOC
    if (c->lumMmxextFilterCode)
        VirtualFree(c->lumMmxextFilterCode, 0, MEM_RELEASE);
    if (c->chrMmxextFilterCode)
        VirtualFree(c->chrMmxextFilterCode, 0, MEM_RELEASE);
#else
    av_free(c->lumMmxextFilterCode);
    av_free(c->chrMmxextFilterCode);
#endif
    c->lumMmxextFilterCode = NULL;
    c->chrMmxextFilterCode = NULL;
#endif /* HAVE_MMX_INLINE */
    return true;
}

bool ff_vive_swc_drop_color_buffers(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_freep(&c->yuvTable);
    av_freep(&c->formatConvBuffer);
    return true;
}

bool ff_vive_swc_stage(uint64_t ctx, uint64_t i, uint64_t *child)
{
    SwsInternal *c = swc_internal(ctx);
    *child = (uintptr_t)c->cascaded_context[i];
    return true;
}

bool ff_vive_swc_drop_intermediates(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    memset(c->cascaded_context, 0, sizeof(c->cascaded_context));
    av_freep(&c->cascaded_tmp[0][0]);
    av_freep(&c->cascaded_tmp[1][0]);
    return true;
}

bool ff_vive_swc_drop_gamma(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_freep(&c->gamma);
    av_freep(&c->inv_gamma);
#if CONFIG_SMALL
    av_freep(&c->xyz2rgb.gamma.in);
#endif

    av_freep(&c->rgb0_scratch);
    av_freep(&c->xyz_scratch);
    return true;
}

bool ff_vive_swc_drop_filters(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    ff_free_filters(c);
    return true;
}

bool ff_vive_swc_free(uint64_t ctx)
{
    SwsInternal *c = swc_internal(ctx);
    av_free(c);
    return true;
}
