/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int compile(SwsContext *sws, SwsOpList *ops, SwsCompiledOp *out)
{
#if CONFIG_LIBSHADERC || CONFIG_LIBGLSLANG
    FFVulkanOpsCtx *s = sws_internal(sws)->hw_priv;
    if (!s) return AVERROR(ENOTSUP);

    /* AVBPrint's inline buffer and the driver pool both retain addresses in
     * this shader. Initialize it directly in the allocation the graph owns. */
    VulkanPriv *p = av_mallocz(sizeof(*p));
    if (!p) return AVERROR(ENOMEM);
    p->s = av_refstruct_ref(s);
    int err = build_program(p, ops);
    if (err < 0) {
        free_program(p);
        return err;
    }
    *out = (SwsCompiledOp){ .slice_align = 0, .block_size = 1,
                            .func = process, .priv = p, .free = free_program };
    return 0;
#else
    return AVERROR(ENOTSUP);
#endif
}
