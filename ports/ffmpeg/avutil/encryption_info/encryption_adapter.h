/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_encryption.h"

#define ENC_PTR(type, p) ((type *)(uintptr_t)(p))
#define ENC_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define ENC_PACKET_ABI sizeof(AVEncryptionInfo), sizeof(AVSubsampleEncryptionInfo)
#define ENC_INIT_ABI sizeof(AVEncryptionInitInfo), sizeof(uint8_t *)
#define ENC_NATIVE_SUBS sizeof(AVSubsampleEncryptionInfo), offsetof(AVSubsampleEncryptionInfo, bytes_of_clear_data), \
                        offsetof(AVSubsampleEncryptionInfo, bytes_of_protected_data), HAVE_BIGENDIAN
#define ENC_WIRE_SUBS 8, 0, 4, 1

bool ff_vive_enc_zero(uint64_t size, uint64_t *ptr)
{
    *ptr = ENC_ADDR(av_mallocz(size));
    return true;
}
bool ff_vive_enc_array(uint64_t count, uint64_t stride, uint64_t *ptr)
{
    *ptr = ENC_ADDR(av_calloc(count, stride));
    return true;
}
bool ff_vive_enc_release(uint64_t ptr)
{
    av_free(ENC_PTR(void, ptr));
    return true;
}
bool ff_vive_enc_copy(uint64_t src, uint64_t dst, uint64_t size)
{
    return vive_enc_copy_bytes(ENC_PTR(const uint8_t, src), size, ENC_PTR(uint8_t, dst), size);
}
bool ff_vive_enc_store(uint64_t ptr, const uint8_t *src, size_t size)
{
    return vive_enc_copy_bytes(src, size, ENC_PTR(uint8_t, ptr), size);
}
bool ff_vive_enc_load(uint64_t ptr, uint8_t *dst, size_t size)
{
    return vive_enc_copy_bytes(ENC_PTR(const uint8_t, ptr), size, dst, size);
}
bool ff_vive_enc_unpack_subs(uint64_t ptr, uint64_t n, const uint8_t *src, size_t size)
{
    return vive_enc_subsamples(src, size, ENC_PTR(uint8_t, ptr), n * sizeof(AVSubsampleEncryptionInfo),
                               n, ENC_WIRE_SUBS, ENC_NATIVE_SUBS);
}
bool ff_vive_enc_pack_subs(uint64_t ptr, uint64_t n, uint8_t *dst, size_t size)
{
    return vive_enc_subsamples(ENC_PTR(const uint8_t, ptr), n * sizeof(AVSubsampleEncryptionInfo), dst, size,
                               n, ENC_NATIVE_SUBS, ENC_WIRE_SUBS);
}

bool ff_vive_enc_packet_fields(uint64_t raw, uint64_t *scheme, uint64_t *crypt, uint64_t *skip,
                               uint64_t *key, uint64_t *ks, uint64_t *iv, uint64_t *vs,
                               uint64_t *subs, uint64_t *n)
{
    const AVEncryptionInfo *p = ENC_PTR(const AVEncryptionInfo, raw);
    *scheme = p->scheme; *crypt = p->crypt_byte_block; *skip = p->skip_byte_block;
    *key = ENC_ADDR(p->key_id); *ks = p->key_id_size;
    *iv = ENC_ADDR(p->iv); *vs = p->iv_size;
    *subs = ENC_ADDR(p->subsamples); *n = p->subsample_count;
    return true;
}
bool ff_vive_enc_put_packet(uint64_t raw, uint64_t key, uint64_t ks, uint64_t iv, uint64_t vs,
                            uint64_t subs, uint64_t n)
{
    AVEncryptionInfo *p = ENC_PTR(AVEncryptionInfo, raw);
    p->key_id = ENC_PTR(uint8_t, key); p->key_id_size = ks;
    p->iv = ENC_PTR(uint8_t, iv); p->iv_size = vs;
    p->subsamples = ENC_PTR(AVSubsampleEncryptionInfo, subs); p->subsample_count = n;
    return true;
}
bool ff_vive_enc_pattern(uint64_t raw, uint64_t scheme, uint64_t crypt, uint64_t skip)
{
    AVEncryptionInfo *p = ENC_PTR(AVEncryptionInfo, raw);
    p->scheme = scheme; p->crypt_byte_block = crypt; p->skip_byte_block = skip;
    return true;
}
bool ff_vive_enc_init_fields(uint64_t raw, uint64_t *sys, uint64_t *ss, uint64_t *keys, uint64_t *n,
                             uint64_t *ks, uint64_t *data, uint64_t *ds, uint64_t *next)
{
    const AVEncryptionInitInfo *p = ENC_PTR(const AVEncryptionInitInfo, raw);
    *sys = ENC_ADDR(p->system_id); *ss = p->system_id_size;
    *keys = ENC_ADDR(p->key_ids); *n = p->num_key_ids; *ks = p->key_id_size;
    *data = ENC_ADDR(p->data); *ds = p->data_size; *next = ENC_ADDR(p->next);
    return true;
}
bool ff_vive_enc_put_init(uint64_t raw, uint64_t sys, uint64_t ss, uint64_t keys, uint64_t n,
                          uint64_t ks, uint64_t data, uint64_t ds)
{
    AVEncryptionInitInfo *p = ENC_PTR(AVEncryptionInitInfo, raw);
    p->system_id = ENC_PTR(uint8_t, sys); p->system_id_size = ss;
    p->key_ids = ENC_PTR(uint8_t *, keys); p->num_key_ids = n; p->key_id_size = ks;
    p->data = ENC_PTR(uint8_t, data); p->data_size = ds;
    return true;
}
bool ff_vive_enc_key_at(uint64_t keys, uint64_t i, uint64_t *ptr)
{
    *ptr = ENC_ADDR(ENC_PTR(uint8_t *, keys)[i]);
    return true;
}
bool ff_vive_enc_put_key(uint64_t keys, uint64_t i, uint64_t ptr)
{
    ENC_PTR(uint8_t *, keys)[i] = ENC_PTR(uint8_t, ptr);
    return true;
}
bool ff_vive_enc_link(uint64_t p, uint64_t next)
{
    ENC_PTR(AVEncryptionInitInfo, p)->next = ENC_PTR(AVEncryptionInitInfo, next);
    return true;
}

AVEncryptionInfo *av_encryption_info_alloc(uint32_t count, uint32_t ks, uint32_t vs)
{
    uint64_t p;
    av_assert0(vive_enc_packet_new(count, ks, vs, ENC_PACKET_ABI, &p));
    return ENC_PTR(AVEncryptionInfo, p);
}
void av_encryption_info_free(AVEncryptionInfo *p)
{
    av_assert0(vive_enc_packet_drop(ENC_ADDR(p)));
}
AVEncryptionInfo *av_encryption_info_clone(const AVEncryptionInfo *src)
{
    uint64_t p;
    av_assert0(vive_enc_clone(ENC_ADDR(src), ENC_PACKET_ABI, &p));
    return ENC_PTR(AVEncryptionInfo, p);
}
AVEncryptionInfo *av_encryption_info_get_side_data(const uint8_t *src, size_t size)
{
    uint64_t p;
    av_assert0(vive_enc_packet_read(src, src ? size : 0, ENC_PACKET_ABI, &p));
    return ENC_PTR(AVEncryptionInfo, p);
}
uint8_t *av_encryption_info_add_side_data(const AVEncryptionInfo *p, size_t *size)
{
    uint64_t need;
    uint8_t *buf;
    if (!vive_enc_packet_size(p->key_id_size, p->iv_size, p->subsample_count, &need))
        return NULL;
    *size = need;
    buf = av_malloc(*size);
    if (buf)
        av_assert0(vive_enc_packet_write(buf, *size, ENC_ADDR(p)));
    return buf;
}
AVEncryptionInitInfo *av_encryption_init_info_alloc(uint32_t ss, uint32_t n, uint32_t ks, uint32_t ds)
{
    uint64_t p;
    av_assert0(vive_enc_init_new(ss, n, ks, ds, ENC_INIT_ABI, &p));
    return ENC_PTR(AVEncryptionInitInfo, p);
}
void av_encryption_init_info_free(AVEncryptionInitInfo *p)
{
    av_assert0(vive_enc_init_drop(ENC_ADDR(p)));
}
AVEncryptionInitInfo *av_encryption_init_info_get_side_data(const uint8_t *src, size_t size)
{
    uint64_t p;
    av_assert0(vive_enc_init_read(src, src ? size : 0, ENC_INIT_ABI, &p));
    return ENC_PTR(AVEncryptionInitInfo, p);
}
uint8_t *av_encryption_init_info_add_side_data(const AVEncryptionInitInfo *p, size_t *size)
{
    uint64_t need, count;
    uint8_t *buf;
    if (!vive_enc_init_size(ENC_ADDR(p), &need, &count))
        return NULL;
    *size = need;
    buf = av_malloc(*size);
    if (buf)
        av_assert0(vive_enc_init_write(buf, *size, ENC_ADDR(p), count));
    return buf;
}
