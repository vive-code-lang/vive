/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vkbuffer.h"

#define VBUF_PTR(t, w) ((t *)(uintptr_t)(w))
#define VBUF_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define VBUF(w) VBUF_PTR(FFVkBuffer, w)
#define VCTX(w) VBUF_PTR(FFVulkanContext, w)
#define PLAN(w) VBUF_PTR(ViveVkBufferPlan, w)
#define RANGES(w) VBUF_PTR(ViveVkRanges, w)

typedef struct ViveVkBufferPlan {
    VkMemoryDedicatedRequirements preference;
    VkMemoryRequirements2 req;
    VkMemoryDedicatedAllocateInfo dedicated;
    VkMemoryAllocateFlagsInfo address_flags;
    VkExternalMemoryBufferCreateInfo external;
    VkImportMemoryHostPointerInfoEXT import;
} ViveVkBufferPlan;

typedef struct ViveVkRanges {
    VkMappedMemoryRange *items, *allocated;
} ViveVkRanges;

static void free_data_buf(void *opaque, uint8_t *data)
{
    av_assert0(vive_vkbuf_dispose(VBUF_ADDR(opaque), VBUF_ADDR(data)));
}
static AVBufferRef *alloc_data_buf(void *opaque, size_t size)
{
    uint64_t ref;
    av_assert0(vive_vkbuf_new_ref(VBUF_ADDR(opaque), size, &ref));
    return VBUF_PTR(AVBufferRef, ref);
}

bool ff_vive_vkb_missing(uint64_t ctx, uint64_t flags)
{
    av_log(VCTX(ctx), AV_LOG_ERROR, "No memory type found for flags 0x%x\n", (unsigned)flags);
    return true;
}

bool ff_vive_vkb_memory_alloc(uint64_t ctx, uint64_t size, uint64_t index, uint64_t chain, uint64_t out, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    VkMemoryAllocateInfo info = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .pNext = VBUF_PTR(void, chain),
                                  .allocationSize = size, .memoryTypeIndex = index };
    *code = (int64_t)s->vkfn.AllocateMemory(s->hwctx->act_dev, &info, s->hwctx->alloc, VBUF_PTR(VkDeviceMemory, out));
    return true;
}

bool ff_vive_vkb_record_flags(uint64_t ctx, uint64_t index, uint64_t output)
{
    *VBUF_PTR(VkMemoryPropertyFlagBits, output) |= VCTX(ctx)->mprops.memoryTypes[index].propertyFlags;
    return true;
}

bool ff_vive_vkb_debug_create(uint64_t ctx, uint64_t size, uint64_t usage, uint64_t flags)
{
    av_log(VCTX(ctx), AV_LOG_DEBUG, "Creating a buffer of %zu bytes, usage: 0x%x, flags: 0x%x\n", (size_t)size, (unsigned)usage, (unsigned)flags);
    return true;
}

bool ff_vive_vkb_spawn(uint64_t ctx, uint64_t buf, uint64_t size, uint64_t usage, uint64_t chain, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    VkBufferCreateInfo info = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .pNext = VBUF_PTR(void, chain),
                                .usage = usage, .sharingMode = VK_SHARING_MODE_EXCLUSIVE, .size = size };
    *code = (int64_t)s->vkfn.CreateBuffer(s->hwctx->act_dev, &info, s->hwctx->alloc, &VBUF(buf)->buf);
    return true;
}

bool ff_vive_vkb_requirements(uint64_t ctx, uint64_t buf, uint64_t plan, uint64_t *preferred, uint64_t *required)
{
    FFVulkanContext *s = VCTX(ctx);
    ViveVkBufferPlan *p = PLAN(plan);
    VkBufferMemoryRequirementsInfo2 desc = { .sType = VK_STRUCTURE_TYPE_BUFFER_MEMORY_REQUIREMENTS_INFO_2, .buffer = VBUF(buf)->buf };
    p->preference = (VkMemoryDedicatedRequirements){ .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS };
    p->req = (VkMemoryRequirements2){ .sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &p->preference };
    s->vkfn.GetBufferMemoryRequirements2(s->hwctx->act_dev, &desc, &p->req);
    *preferred = p->preference.prefersDedicatedAllocation;
    *required = p->preference.requiresDedicatedAllocation;
    return true;
}

bool ff_vive_vkb_dedicated(uint64_t plan, uint64_t buf, uint64_t chain, uint64_t *desc)
{
    ViveVkBufferPlan *p = PLAN(plan);
    p->dedicated = (VkMemoryDedicatedAllocateInfo){ .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO,
                                                   .pNext = VBUF_PTR(void, chain), .buffer = VBUF(buf)->buf };
    *desc = VBUF_ADDR(&p->dedicated);
    return true;
}

bool ff_vive_vkb_address_chain(uint64_t plan, uint64_t chain, uint64_t *desc)
{
    ViveVkBufferPlan *p = PLAN(plan);
    p->address_flags = (VkMemoryAllocateFlagsInfo){ .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO,
                                                   .pNext = VBUF_PTR(void, chain), .flags = VK_MEMORY_ALLOCATE_DEVICE_ADDRESS_BIT };
    *desc = VBUF_ADDR(&p->address_flags);
    return true;
}

bool ff_vive_vkb_allocate_req(uint64_t ctx, uint64_t buf, uint64_t plan, uint64_t flags, uint64_t chain, uint64_t *status)
{
    FFVkBuffer *b = VBUF(buf);
    *status = (int64_t)ff_vk_alloc_mem(VCTX(ctx), &PLAN(plan)->req.memoryRequirements, flags, VBUF_PTR(void, chain), &b->flags, &b->mem);
    return true;
}

bool ff_vive_vkb_bind_memory(uint64_t ctx, uint64_t buf, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    *code = (int64_t)s->vkfn.BindBufferMemory(s->hwctx->act_dev, VBUF(buf)->buf, VBUF(buf)->mem, 0);
    return true;
}

bool ff_vive_vkb_device_address(uint64_t ctx, uint64_t buf)
{
    FFVulkanContext *s = VCTX(ctx);
    VkBufferDeviceAddressInfo d = { .sType = VK_STRUCTURE_TYPE_BUFFER_DEVICE_ADDRESS_INFO, .buffer = VBUF(buf)->buf };
    VBUF(buf)->address = s->vkfn.GetBufferDeviceAddress(s->hwctx->act_dev, &d);
    return true;
}

bool ff_vive_vkb_publish_size(uint64_t buf, uint64_t size)
{
    VBUF(buf)->size = size;
    return true;
}

bool ff_vive_vkb_report(uint64_t ctx, uint64_t kind, uint64_t code)
{
    static const char *const errors[] = {
        "Failed to create buffer: %s\n", "Failed to bind memory to buffer: %s\n",
        "Failed to map buffer memory: %s\n", "Failed to invalidate memory: %s\n",
        "Failed to flush memory: %s\n",
    };
    av_log(VCTX(ctx), AV_LOG_ERROR, errors[kind], ff_vk_ret2str((VkResult)code));
    return true;
}

bool ff_vive_vkb_item(uint64_t table, uint64_t i, uint64_t *buf)
{
    *buf = VBUF_ADDR(VBUF_PTR(FFVkBuffer *, table)[i]);
    return true;
}

bool ff_vive_vkb_map_memory(uint64_t ctx, uint64_t buf, uint64_t *addr, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    void *data = NULL;
    *code = (int64_t)s->vkfn.MapMemory(s->hwctx->act_dev, VBUF(buf)->mem, 0, VK_WHOLE_SIZE, 0, &data);
    *addr = VBUF_ADDR(data);
    return true;
}

bool ff_vive_vkb_set_mapping(uint64_t buf, uint64_t addr)
{
    VBUF(buf)->mapped_mem = VBUF_PTR(uint8_t, addr);
    return true;
}

bool ff_vive_vkb_set_out(uint64_t table, uint64_t i, uint64_t addr)
{
    VBUF_PTR(uint8_t *, table)[i] = VBUF_PTR(uint8_t, addr);
    return true;
}

bool ff_vive_vkb_range_flags(uint64_t buf, uint64_t *flags, uint64_t *host)
{
    *flags = VBUF(buf)->flags;
    *host = VBUF_ADDR(VBUF(buf)->host_ref);
    return true;
}

bool ff_vive_vkb_grow(uint64_t work, uint64_t used, uint64_t total, uint64_t *ok)
{
    ViveVkRanges *r = RANGES(work);
    r->allocated = av_malloc_array(total, sizeof(*r->allocated));
    *ok = r->allocated != NULL;
    if (r->allocated) {
        memcpy(r->allocated, r->items, used * sizeof(*r->items));
        r->items = r->allocated;
    }
    return true;
}

bool ff_vive_vkb_range(uint64_t work, uint64_t i, uint64_t buf, uint64_t offset, uint64_t size)
{
    RANGES(work)->items[i] = (VkMappedMemoryRange){ .sType = VK_STRUCTURE_TYPE_MAPPED_MEMORY_RANGE,
                                                    .memory = VBUF(buf)->mem, .offset = offset, .size = size };
    return true;
}

bool ff_vive_vkb_writeback(uint64_t ctx, uint64_t work, uint64_t n, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    *code = (int64_t)s->vkfn.FlushMappedMemoryRanges(s->hwctx->act_dev, n, RANGES(work)->items);
    return true;
}

bool ff_vive_vkb_invalidate(uint64_t ctx, uint64_t work, uint64_t n, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    *code = (int64_t)s->vkfn.InvalidateMappedMemoryRanges(s->hwctx->act_dev, n, RANGES(work)->items);
    return true;
}

bool ff_vive_vkb_unmap_memory(uint64_t ctx, uint64_t buf)
{
    FFVulkanContext *s = VCTX(ctx);
    s->vkfn.UnmapMemory(s->hwctx->act_dev, VBUF(buf)->mem);
    return true;
}

bool ff_vive_vkb_has_device(uint64_t ctx, uint64_t *exists)
{
    *exists = VCTX(ctx)->hwctx != NULL;
    return true;
}

bool ff_vive_vkb_handles(uint64_t buf, uint64_t *raw, uint64_t *memory, uint64_t *host, uint64_t *mapped)
{
    FFVkBuffer *b = VBUF(buf);
    *raw = b->buf != VK_NULL_HANDLE;
    *memory = b->mem != VK_NULL_HANDLE;
    *host = VBUF_ADDR(b->host_ref);
    *mapped = VBUF_ADDR(b->mapped_mem);
    return true;
}

bool ff_vive_vkb_unmap_one(uint64_t ctx, uint64_t buf)
{
    ff_vk_unmap_buffer(VCTX(ctx), VBUF(buf), 0);
    return true;
}

bool ff_vive_vkb_destroy_buf(uint64_t ctx, uint64_t buf)
{
    FFVulkanContext *s = VCTX(ctx);
    s->vkfn.DestroyBuffer(s->hwctx->act_dev, VBUF(buf)->buf, s->hwctx->alloc);
    return true;
}

bool ff_vive_vkb_free_memory(uint64_t ctx, uint64_t buf)
{
    FFVulkanContext *s = VCTX(ctx);
    s->vkfn.FreeMemory(s->hwctx->act_dev, VBUF(buf)->mem, s->hwctx->alloc);
    return true;
}

bool ff_vive_vkb_drop_host(uint64_t buf)
{
    av_buffer_unref(&VBUF(buf)->host_ref);
    return true;
}

bool ff_vive_vkb_clear_handles(uint64_t buf)
{
    VBUF(buf)->buf = VK_NULL_HANDLE;
    VBUF(buf)->mem = VK_NULL_HANDLE;
    VBUF(buf)->mapped_mem = NULL;
    return true;
}

bool ff_vive_vkb_zero_record(uint64_t size, uint64_t *p)
{
    *p = VBUF_ADDR(av_mallocz(size));
    return true;
}

bool ff_vive_vkb_free_record(uint64_t p)
{
    av_free(VBUF_PTR(void, p));
    return true;
}

bool ff_vive_vkb_wrap_record(uint64_t ctx, uint64_t buf, uint64_t size, uint64_t *ref)
{
    *ref = VBUF_ADDR(av_buffer_create(VBUF_PTR(uint8_t, buf), size, free_data_buf, VCTX(ctx), 0));
    return true;
}

bool ff_vive_vkb_set_result(uint64_t slot, uint64_t ref)
{
    *VBUF_PTR(AVBufferRef *, slot) = VBUF_PTR(AVBufferRef, ref);
    return true;
}

bool ff_vive_vkb_pool_at(uint64_t slot, uint64_t *pool)
{
    *pool = VBUF_ADDR(*VBUF_PTR(AVBufferPool *, slot));
    return true;
}

bool ff_vive_vkb_new_pool(uint64_t ctx, uint64_t slot, uint64_t *pool)
{
    AVBufferPool **out = VBUF_PTR(AVBufferPool *, slot);
    *out = av_buffer_pool_init2(sizeof(FFVkBuffer), VCTX(ctx), alloc_data_buf, NULL);
    *pool = VBUF_ADDR(*out);
    return true;
}

bool ff_vive_vkb_fetch(uint64_t pool, uint64_t *ref)
{
    *ref = VBUF_ADDR(av_buffer_pool_get(VBUF_PTR(AVBufferPool, pool)));
    return true;
}

bool ff_vive_vkb_info(uint64_t ref, uint64_t *data, uint64_t *size)
{
    const AVBufferRef *r = VBUF_PTR(const AVBufferRef, ref);
    *data = VBUF_ADDR(r->data);
    *size = r->size;
    return true;
}

bool ff_vive_vkb_capacity(uint64_t buf, uint64_t *size)
{
    *size = VBUF(buf)->size;
    return true;
}

bool ff_vive_vkb_reset(uint64_t buf)
{
    memset(VBUF(buf), 0, sizeof(FFVkBuffer));
    return true;
}

bool ff_vive_vkb_create_buf(uint64_t ctx, uint64_t buf, uint64_t size, uint64_t chain, uint64_t usage, uint64_t flags, uint64_t *code)
{
    *code = (int64_t)ff_vk_create_buf(VCTX(ctx), VBUF(buf), size, VBUF_PTR(void, chain), NULL, usage, flags);
    return true;
}

bool ff_vive_vkb_map_one(uint64_t ctx, uint64_t buf, uint64_t *code)
{
    *code = (int64_t)ff_vk_map_buffer(VCTX(ctx), VBUF(buf), &VBUF(buf)->mapped_mem, 0);
    return true;
}

bool ff_vive_vkb_retain(uint64_t ref, uint64_t *held)
{
    *held = VBUF_ADDR(av_buffer_ref(VBUF_PTR(const AVBufferRef, ref)));
    return true;
}

bool ff_vive_vkb_drop(uint64_t ref)
{
    AVBufferRef *p = VBUF_PTR(AVBufferRef, ref);
    av_buffer_unref(&p);
    return true;
}

bool ff_vive_vkb_host_props(uint64_t ctx, uint64_t plan, uint64_t aligned, uint64_t want_address, uint64_t *types, uint64_t *create_chain, uint64_t *import_chain, uint64_t *code)
{
    FFVulkanContext *s = VCTX(ctx);
    ViveVkBufferPlan *p = PLAN(plan);
    VkMemoryHostPointerPropertiesEXT properties = { .sType = VK_STRUCTURE_TYPE_MEMORY_HOST_POINTER_PROPERTIES_EXT };
    p->external = (VkExternalMemoryBufferCreateInfo){ .sType = VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO,
                                                      .handleTypes = VK_EXTERNAL_MEMORY_HANDLE_TYPE_HOST_ALLOCATION_BIT_EXT };
    p->address_flags = (VkMemoryAllocateFlagsInfo){ .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO,
                                                   .flags = VK_MEMORY_ALLOCATE_DEVICE_ADDRESS_BIT };
    p->import = (VkImportMemoryHostPointerInfoEXT){ .sType = VK_STRUCTURE_TYPE_IMPORT_MEMORY_HOST_POINTER_INFO_EXT,
                                                  .handleType = VK_EXTERNAL_MEMORY_HANDLE_TYPE_HOST_ALLOCATION_BIT_EXT,
                                                  .pHostPointer = VBUF_PTR(void, aligned),
                                                  .pNext = want_address ? &p->address_flags : NULL };
    *code = (int64_t)s->vkfn.GetMemoryHostPointerPropertiesEXT(s->hwctx->act_dev, p->import.handleType,
                                                             p->import.pHostPointer, &properties);
    *types = properties.memoryTypeBits;
    *create_chain = VBUF_ADDR(&p->external);
    *import_chain = VBUF_ADDR(&p->import);
    return true;
}

bool ff_vive_vkb_prepare_import(uint64_t ctx, uint64_t plan, uint64_t size, uint64_t allowed)
{
    PLAN(plan)->req.memoryRequirements = (VkMemoryRequirements){
        .size = size, .alignment = VCTX(ctx)->hprops.minImportedHostPointerAlignment,
        .memoryTypeBits = allowed,
    };
    return true;
}

bool ff_vive_vkb_publish_host(uint64_t buf, uint64_t ref, uint64_t src, uint64_t offset, uint64_t size, uint64_t coherent)
{
    FFVkBuffer *b = VBUF(buf);
    b->host_ref = VBUF_PTR(AVBufferRef, ref);
    b->virtual_offset = offset;
    b->address += offset;
    b->mapped_mem = VBUF_PTR(uint8_t, src);
    b->size = size - offset;
    b->flags |= coherent;
    return true;
}

int ff_vk_alloc_mem(FFVulkanContext *s, VkMemoryRequirements *req, VkMemoryPropertyFlagBits flags,
                    void *chain, VkMemoryPropertyFlagBits *out_flags, VkDeviceMemory *mem)
{
    uint64_t index, rc;
    av_assert0(vive_vkbuf_select((const uint8_t *)s->mprops.memoryTypes, sizeof(s->mprops.memoryTypes),
                                 s->mprops.memoryTypeCount, sizeof(VkMemoryType), offsetof(VkMemoryType, propertyFlags),
                                 HAVE_BIGENDIAN, req->memoryTypeBits, flags, &index));
    av_assert0(vive_vkbuf_allocate(VBUF_ADDR(s), req->size, index, s->mprops.memoryTypeCount, flags, VBUF_ADDR(chain),
                                   VBUF_ADDR(out_flags), VBUF_ADDR(mem), AVERROR(EINVAL), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_create_buf(FFVulkanContext *s, FFVkBuffer *buf, size_t size, void *next, void *alloc_next,
                     VkBufferUsageFlags usage, VkMemoryPropertyFlagBits flags)
{
    ViveVkBufferPlan plan;
    uint64_t rc;
    av_assert0(vive_vkbuf_create(VBUF_ADDR(s), VBUF_ADDR(buf), VBUF_ADDR(&plan), size, VBUF_ADDR(next),
                                 VBUF_ADDR(alloc_next), usage, flags, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT,
                                 VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT, s->props.properties.limits.minMemoryMapAlignment,
                                 SIZE_MAX, AVERROR_EXTERNAL, &rc));
    return (int)rc;
}
static int vbuf_mappings(FFVulkanContext *s, FFVkBuffer **buf, uint8_t **out, int count, int refresh, int undo)
{
    VkMappedMemoryRange local[64];
    ViveVkRanges list = { .items = local };
    uint64_t rc;
    av_assert0(vive_vkbuf_mappings(VBUF_ADDR(s), VBUF_ADDR(buf), VBUF_ADDR(out), (int64_t)count, VBUF_ADDR(&list),
                                   FF_ARRAY_ELEMS(local), VK_MEMORY_PROPERTY_HOST_COHERENT_BIT, refresh, undo,
                                   AVERROR_EXTERNAL, AVERROR(ENOMEM), &rc));
    if (list.allocated)
        av_free(list.allocated);
    return (int)rc;
}
int ff_vk_map_buffers(FFVulkanContext *s, FFVkBuffer **buf, uint8_t *mem[], int n, int invalidate)
{
    return vbuf_mappings(s, buf, mem, n, invalidate, 0);
}
int ff_vk_unmap_buffers(FFVulkanContext *s, FFVkBuffer **buf, int n, int flush)
{
    return vbuf_mappings(s, buf, NULL, n, flush, 1);
}
int ff_vk_flush_buffer(FFVulkanContext *s, FFVkBuffer *buf, VkDeviceSize offset, VkDeviceSize size, int flush)
{
    VkMappedMemoryRange one;
    ViveVkRanges list = { .items = &one };
    uint64_t rc;
    av_assert0(vive_vkbuf_flush_one(VBUF_ADDR(s), VBUF_ADDR(buf), VBUF_ADDR(&list), offset, size, flush,
                                    VK_MEMORY_PROPERTY_HOST_COHERENT_BIT, AVERROR_EXTERNAL, &rc));
    return (int)rc;
}
void ff_vk_free_buf(FFVulkanContext *s, FFVkBuffer *buf)
{
    av_assert0(vive_vkbuf_release_buf(VBUF_ADDR(s), VBUF_ADDR(buf)));
}
int ff_vk_get_pooled_buffer(FFVulkanContext *s, AVBufferPool **pool, AVBufferRef **out, VkBufferUsageFlags usage,
                            void *chain, size_t size, VkMemoryPropertyFlagBits props)
{
    uint64_t rc;
    av_assert0(vive_vkbuf_pooled(VBUF_ADDR(s), VBUF_ADDR(pool), VBUF_ADDR(out), size, VBUF_ADDR(chain), usage, props,
                                 VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT, AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_host_map_buffer(FFVulkanContext *s, AVBufferRef **out, uint8_t *src, const AVBufferRef *backing,
                          VkBufferUsageFlags usage)
{
    ViveVkBufferPlan plan;
    uint64_t rc;
    av_assert0(vive_vkbuf_host_map(VBUF_ADDR(s), VBUF_ADDR(out), VBUF_ADDR(src), VBUF_ADDR(backing), VBUF_ADDR(&plan),
                                   usage, sizeof(FFVkBuffer), s->props.properties.limits.minMemoryMapAlignment,
                                   s->hprops.minImportedHostPointerAlignment, SIZE_MAX, VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT,
                                   VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT, VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
                                   AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXTERNAL, &rc));
    return (int)rc;
}
#undef VBUF_PTR
#undef VBUF_ADDR
#undef VBUF
#undef VCTX
#undef PLAN
#undef RANGES
