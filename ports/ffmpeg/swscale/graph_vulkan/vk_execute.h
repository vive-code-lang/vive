/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_graph_copy.h>

typedef struct ImageDispatch {
    VulkanPriv *p;
    FFVkExecContext *exec;
    AVFrame *frames[2];
    VkImageView views[2][4];
    VkImageMemoryBarrier2 barriers[2 * AV_NUM_DATA_POINTERS];
    int nb_barriers, err;
    bool transfer;
    uint64_t groups_x, groups_y;
} ImageDispatch;

static int open_pool(VulkanPriv *p)
{
    int rc = ff_vk_exec_pool_init(&p->s->vkctx, p->s->qf, &p->pool, 1, 0, 0, 0, NULL);
    p->has_pool = rc >= 0;
    if (rc < 0) p->pool = (FFVkExecPool){0};
    return rc;
}

static int image_usage(ImageDispatch *i, unsigned role)
{
    VulkanPriv *p = i->p;
    AVFrame *f = i->frames[role];
    AVHWFramesContext *fc = (AVHWFramesContext *)f->hw_frames_ctx->data;
    AVVulkanFramesContext *vf = fc->hwctx;
    AVVkFrame *image = (AVVkFrame *)f->data[0];
    VkImageUsageFlags required = i->transfer ? (role ? VK_IMAGE_USAGE_TRANSFER_DST_BIT :
                                                         VK_IMAGE_USAGE_TRANSFER_SRC_BIT) :
                                               VK_IMAGE_USAGE_STORAGE_BIT;
    if (!(vf->usage & required)) return AVERROR(ENOTSUP);
    if (i->transfer) return 0;
    if ((image->tiling == VK_IMAGE_TILING_LINEAR && !p->linear[role]) ||
        (image->tiling == VK_IMAGE_TILING_OPTIMAL && !p->optimal[role]))
        return AVERROR(ENOTSUP);
    if (!(vf->img_flags & VK_IMAGE_CREATE_MUTABLE_FORMAT_BIT)) {
        unsigned images = ff_vk_count_images(image);
        for (unsigned b = 0; b < p->planes[role]; b++) {
            unsigned plane = (p->order[role] >> (8 * b)) & 255;
            if (vf->format[FFMIN(plane, images - 1)] != p->view[role]) return AVERROR(ENOTSUP);
        }
    }
    return 0;
}

bool ff_vive_sws_vk_exec_step(uint64_t state, uint64_t phase, uint64_t role)
{
    ImageDispatch *i = (ImageDispatch *)(uintptr_t)state;
    VulkanPriv *p = i->p;
    FFVulkanContext *vk = &p->s->vkctx;
    FFVkExecContext *ec = i->exec;
    AVFrame *f = i->frames[role];
    const VkPipelineStageFlags2 stage = i->transfer ? VK_PIPELINE_STAGE_2_COPY_BIT :
                                                     VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT;
    switch (phase) {
    case 10: i->err = image_usage(i, role); break;
    case 0:
        if (!p->has_pool) {
            i->err = open_pool(p);
            if (i->err < 0) break;
            if (p->has_shader) {
                i->err = ff_vk_shader_register_exec(vk, &p->pool, &p->shd);
                if (i->err < 0) {
                    ff_vk_exec_pool_free(vk, &p->pool);
                    p->pool = (FFVkExecPool){0};
                    p->has_pool = false;
                    break;
                }
            }
        }
        i->exec = ff_vk_exec_get(vk, &p->pool);
        i->err = ff_vk_exec_start(vk, i->exec);
        break;
    case 1:
        i->err = ff_vk_exec_add_dep_frame(vk, ec, f, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, stage);
        break;
    case 4:
        ff_vk_frame_barrier(vk, ec, f, i->barriers, &i->nb_barriers,
                            VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, stage,
                            i->transfer ? (role ? VK_ACCESS_2_TRANSFER_WRITE_BIT : VK_ACCESS_2_TRANSFER_READ_BIT) :
                                          (role ? VK_ACCESS_2_SHADER_WRITE_BIT : VK_ACCESS_2_SHADER_READ_BIT),
                            i->transfer ? (role ? VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL : VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL) :
                                          VK_IMAGE_LAYOUT_GENERAL,
                            ((AVVkFrame *)f->data[0])->queue_family[0] == VK_QUEUE_FAMILY_IGNORED ?
                                VK_QUEUE_FAMILY_IGNORED : (uint32_t)p->s->qf->idx);
        break;
    case 5:
        vk->vkfn.CmdPipelineBarrier2(ec->buf, &(VkDependencyInfo) {
            .sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .pImageMemoryBarriers = i->barriers,
            .imageMemoryBarrierCount = i->nb_barriers,
        });
        break;
    case 6: ff_vk_exec_bind_shader(vk, ec, &p->shd); break;
    case 7: vk->vkfn.CmdDispatch(ec->buf, i->groups_x, i->groups_y, 1); break;
    case 8: i->err = ff_vk_exec_submit(vk, ec); break;
    case 9: ff_vk_exec_wait(vk, ec); break;
    }
    return i->err >= 0;
}

static VkImage plane_image(AVFrame *frame, unsigned plane)
{
    AVVkFrame *f = (AVVkFrame *)frame->data[0];
    return f->img[FFMIN(plane, ff_vk_count_images(f) - 1)];
}

bool ff_vive_sws_vk_plane(uint64_t state, uint64_t action, uint64_t role, uint64_t binding,
                          uint64_t plane, uint64_t source, uint64_t width, uint64_t height)
{
    ImageDispatch *i = (ImageDispatch *)(uintptr_t)state;
    VulkanPriv *p = i->p;
    FFVulkanContext *vk = &p->s->vkctx;
    AVFrame *f = i->frames[role];
    if (action == 0) {
        VkImageViewUsageCreateInfo usage = { .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_USAGE_CREATE_INFO,
                                             .usage = VK_IMAGE_USAGE_STORAGE_BIT };
        VkImageViewCreateInfo view = {
            .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .pNext = &usage,
            .image = plane_image(f, plane), .viewType = VK_IMAGE_VIEW_TYPE_2D,
            .format = p->view[role],
            .subresourceRange = { .aspectMask = ff_vk_aspect_flag(f, plane), .levelCount = 1, .layerCount = 1 },
        };
        VkResult rc = vk->vkfn.CreateImageView(vk->hwctx->act_dev, &view, vk->hwctx->alloc,
                                               &i->views[role][binding]);
        if (rc != VK_SUCCESS) i->err = AVERROR_EXTERNAL;
    } else if (action == 1) {
        i->err = ff_vk_shader_update_img(vk, i->exec, &p->shd, 0, role, binding,
                                         i->views[role][binding], VK_IMAGE_LAYOUT_GENERAL, VK_NULL_HANDLE);
    } else {
        AVFrame *src = i->frames[0], *dst = i->frames[1];
        const VkImageCopy area = {
            .srcSubresource = { .aspectMask = ff_vk_aspect_flag(src, source), .layerCount = 1 },
            .dstSubresource = { .aspectMask = ff_vk_aspect_flag(dst, plane), .layerCount = 1 },
            .extent = { width, height, 1 },
        };
        p->s->copy_image(i->exec->buf, plane_image(src, source), VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
                              plane_image(dst, plane), VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &area);
    }
    return i->err >= 0;
}

static void dispatch_images(VulkanPriv *p, const SwsFrame *in, const SwsFrame *out, bool transfer)
{
    ImageDispatch i = { .p = p, .transfer = transfer,
                        .frames = { (AVFrame *)in->avframe, (AVFrame *)out->avframe } };
    if (transfer && i.frames[0]->data[0] == i.frames[1]->data[0]) return;
    AVHWFramesContext *fc = (AVHWFramesContext *)i.frames[1]->hw_frames_ctx->data;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fc->sw_format);
#if CONFIG_LIBGLSLANG || CONFIG_LIBSHADERC
    if (!transfer) {
        av_assert0(vive_sws_vk_rect(i.frames[0]->width, i.frames[0]->height, p->shd.lg_size[0],
                                    p->shd.lg_size[1], &i.groups_x, &i.groups_y));
    }
#endif
    bool ok = vive_sws_vk_execute((uintptr_t)&i, transfer, p->planes[0], p->planes[1],
                                  p->order[0], p->order[1], i.frames[1]->width, i.frames[1]->height,
                                  d->log2_chroma_w, d->log2_chroma_h);
    FFVulkanContext *vk = &p->s->vkctx;
    if (!ok) {
        p->s->frame_error = i.err < 0 ? i.err : AVERROR(EINVAL);
        if (i.exec) {
            /* start() waited on the previous submission, then reset its fence.
             * Discard the failed command buffer with its unsignalled fence. */
            i.exec->had_submission = 0;
            ff_vk_exec_pool_free(vk, &p->pool);
            p->pool = (FFVkExecPool){0};
            p->has_pool = false;
        }
    }
    for (int r = 0; r < 2; r++)
        for (int b = 0; b < 4; b++)
            if (i.views[r][b])
                vk->vkfn.DestroyImageView(vk->hwctx->act_dev, i.views[r][b], vk->hwctx->alloc);
}

static void process(const SwsOpExec *exec, const void *priv,
                    int x_start, int y_start, int x_end, int y_end)
{
    dispatch_images((VulkanPriv *)priv, exec->in_frame, exec->out_frame, false);
}

static void copy_images(const SwsFrame *out, const SwsFrame *in, int y, int h, const SwsPass *pass)
{
    dispatch_images(pass->priv, in, out, true);
}

static void free_program(void *priv)
{
    VulkanPriv *p = priv;
    if (p->has_pool) ff_vk_exec_pool_free(&p->s->vkctx, &p->pool);
    if (p->has_shader) ff_vk_shader_free(&p->s->vkctx, &p->shd);
    av_refstruct_unref(&p->s);
    av_free(p);
}

int ff_vive_sws_vk_result(SwsContext *ctx)
{
    FFVulkanOpsCtx *s = sws_internal(ctx)->hw_priv;
    if (!s) return 0;
    int err = s->frame_error;
    s->frame_error = 0;
    return err;
}

int ff_vive_sws_vk_copy_pass(SwsGraph *g, const SwsFormat *dst, const SwsOpList *ops,
                             SwsPass *input, SwsPass **output)
{
    FFVulkanOpsCtx *s = sws_internal(g->ctx)->hw_priv;
    if (!s) return AVERROR(ENOTSUP);
    VulkanPriv *p = av_mallocz(sizeof(*p));
    if (!p) return AVERROR(ENOMEM);
    p->s = av_refstruct_ref(s);
    int err = open_pool(p);
    if (err >= 0) {
        const SwsOp *op = ops ? ff_sws_op_list_input(ops) : NULL;
        int n = op ? (op->rw.packed ? 1 : op->rw.elems) : av_pix_fmt_count_planes(dst->format);
        p->planes[0] = p->planes[1] = n;
        for (int j = 0; j < n; j++) {
            p->order[0] |= (uint64_t)(op ? ops->order_src.in[j] : j) << (8 * j);
            p->order[1] |= (uint64_t)(op ? ops->order_dst.in[j] : j) << (8 * j);
        }
        err = ff_sws_graph_add_pass(g, dst->format, dst->width, dst->height, input, 0, p,
                                    copy_images, output);
    }
    if (err < 0) free_program(p);
    else (*output)->free = free_program;
    return err;
}
