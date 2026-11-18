/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ShaderBuild {
    VulkanPriv *p;
    SwsOpList *ops;
    FFVulkanDescriptorSetBinding descriptors[8];
    unsigned nb_descriptors;
    uint8_t *spirv;
    size_t spirv_size;
    void *opaque;
    int err;
} ShaderBuild;

bool ff_vive_sws_vk_text(uint64_t state, const uint8_t *bytes, size_t length)
{
    ShaderBuild *t = (ShaderBuild *)(uintptr_t)state;
    av_bprint_append_data(&t->p->shd.src, (const char *)bytes, length);
    return true;
}

bool ff_vive_sws_vk_chunk(uint64_t state, uint8_t *bytes, size_t capacity, uint64_t length)
{
    return ff_vive_sws_vk_text(state, bytes, length);
}

bool ff_vive_sws_vk_operation(uint64_t state, uint64_t index, uint64_t *tag, uint64_t *kind,
                              uint64_t *elems, uint64_t *packed, uint64_t *frac, uint64_t *swizzle)
{
    const SwsOp *op = &((ShaderBuild *)(uintptr_t)state)->ops->ops[index];
    *tag = op->op; *kind = op->type;
    *elems = *packed = *frac = *swizzle = 0;
    if (op->op == SWS_OP_READ || op->op == SWS_OP_WRITE) {
        *elems = op->rw.elems;
        *packed = op->rw.packed;
    }
    if (op->op == SWS_OP_READ || op->op == SWS_OP_WRITE || op->op == SWS_OP_CLEAR)
        *frac = op->rw.frac;
    if (op->op == SWS_OP_SWIZZLE)
        for (int c = 0; c < 4; c++)
            *swizzle |= (uint64_t)op->swizzle.in[c] << (8 * c);
    return true;
}

bool ff_vive_sws_vk_constant(uint64_t state, uint64_t index, uint64_t lane, uint64_t *n, uint64_t *den)
{
    const SwsOp *op = &((ShaderBuild *)(uintptr_t)state)->ops->ops[index];
    *n = op->c.q4[lane].num;
    *den = op->c.q4[lane].den;
    return true;
}

bool ff_vive_sws_vk_descriptor(uint64_t state, uint64_t output, uint64_t kind, uint64_t planes,
                               uint64_t components)
{
    ShaderBuild *t = (ShaderBuild *)(uintptr_t)state;
    /* The shader consumes raw plane elements. A B8G8R8A8 image, for example,
     * needs a compatible R8G8B8A8_UINT view so that the graph's swizzle runs
     * exactly once and the image is a supported storage format. */
    static const struct StorageView { VkFormat format; const char *layout; } views[][4] = {
        [SWS_PIXEL_U8] = {{VK_FORMAT_R8_UINT, "r8ui"}, {VK_FORMAT_R8G8_UINT, "rg8ui"},
                          {VK_FORMAT_R8G8B8_UINT, "rgba8ui"}, {VK_FORMAT_R8G8B8A8_UINT, "rgba8ui"}},
        [SWS_PIXEL_U16] = {{VK_FORMAT_R16_UINT, "r16ui"}, {VK_FORMAT_R16G16_UINT, "rg16ui"},
                           {VK_FORMAT_R16G16B16_UINT, "rgba16ui"}, {VK_FORMAT_R16G16B16A16_UINT, "rgba16ui"}},
        [SWS_PIXEL_U32] = {{VK_FORMAT_R32_UINT, "r32ui"}, {VK_FORMAT_R32G32_UINT, "rg32ui"},
                           {VK_FORMAT_R32G32B32_UINT, "rgba32ui"}, {VK_FORMAT_R32G32B32A32_UINT, "rgba32ui"}},
        [SWS_PIXEL_F32] = {{VK_FORMAT_R32_SFLOAT, "r32f"}, {VK_FORMAT_R32G32_SFLOAT, "rg32f"},
                           {VK_FORMAT_R32G32B32_SFLOAT, "rgba32f"}, {VK_FORMAT_R32G32B32A32_SFLOAT, "rgba32f"}},
    };
    struct StorageView view = views[kind][components - 1];
    FFVulkanContext *vk = &t->p->s->vkctx;
    VkFormatProperties2 props = { .sType = VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_2 };
    vk->vkfn.GetPhysicalDeviceFormatProperties2(vk->hwctx->phys_dev, view.format, &props);
    t->p->linear[output] = !!(props.formatProperties.linearTilingFeatures & VK_FORMAT_FEATURE_STORAGE_IMAGE_BIT);
    t->p->optimal[output] = !!(props.formatProperties.optimalTilingFeatures & VK_FORMAT_FEATURE_STORAGE_IMAGE_BIT);
    if (!t->p->linear[output] && !t->p->optimal[output]) {
        t->err = AVERROR(ENOTSUP);
        return false;
    }
    t->p->view[output] = view.format;
    t->p->planes[output] = planes;
    t->p->order[output] = 0;
    const uint8_t *map = output ? t->ops->order_dst.in : t->ops->order_src.in;
    for (int i = 0; i < planes; i++)
        t->p->order[output] |= (uint64_t)map[i] << (8 * i);
    t->descriptors[t->nb_descriptors++] = (FFVulkanDescriptorSetBinding) {
        .name = output ? "dst_img" : "src_img", .type = VK_DESCRIPTOR_TYPE_STORAGE_IMAGE,
        .mem_layout = view.layout, .mem_quali = output ? "writeonly" : "readonly",
        .dimensions = 2, .elems = planes, .stages = VK_SHADER_STAGE_COMPUTE_BIT,
    };
    return true;
}

bool ff_vive_sws_vk_shader_step(uint64_t state, uint64_t step)
{
    ShaderBuild *t = (ShaderBuild *)(uintptr_t)state;
    FFVulkanOpsCtx *s = t->p->s;
    FFVulkanShader *shd = &t->p->shd;
    switch (step) {
    case 0: {
        const VkPhysicalDeviceLimits *limits = &s->vkctx.props.properties.limits;
        uint64_t x, y;
        av_assert0(vive_sws_vk_workgroup(limits->maxComputeWorkGroupSize[0], limits->maxComputeWorkGroupSize[1],
                                         limits->maxComputeWorkGroupInvocations, &x, &y));
        t->err = ff_vk_shader_init(&s->vkctx, shd, "sws_pass", VK_SHADER_STAGE_COMPUTE_BIT,
                                   NULL, 0, x, y, 1, 0);
        t->p->has_shader = t->err >= 0;
        break;
    }
    case 1:
        t->err = ff_vk_shader_add_descriptor_set(&s->vkctx, shd, t->descriptors,
                                                  t->nb_descriptors, 0, 0);
        break;
    case 2:
        t->err = s->spvc->compile_shader(&s->vkctx, s->spvc, shd, &t->spirv, &t->spirv_size,
                                          "main", &t->opaque);
        break;
    case 3:
        t->err = ff_vk_shader_link(&s->vkctx, shd, t->spirv, t->spirv_size, "main");
        break;
    case 4:
        if (t->opaque) s->spvc->free_shader(s->spvc, &t->opaque);
        return true;
    case 5:
        t->err = open_pool(t->p);
        break;
    case 6:
        t->err = ff_vk_shader_register_exec(&s->vkctx, &t->p->pool, shd);
        break;
    }
    return t->err >= 0;
}

static int build_program(VulkanPriv *p, SwsOpList *ops)
{
    ShaderBuild t = { .p = p, .ops = ops };
    uint8_t digits[16];
    if (vive_sws_vk_shader((uintptr_t)&t, digits, sizeof(digits), ops->num_ops,
                           ops->src.interlaced || ops->dst.interlaced, ops->ops[0].type))
        return 0;
    return t.err < 0 ? t.err : AVERROR(ENOTSUP);
}
