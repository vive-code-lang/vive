/* SPDX-License-Identifier: LGPL-2.1-or-later */
int ff_dtls_export_materials(URLContext *h,char *dst,size_t size)
{
#if HAVE_SECPKGCONTEXT_KEYINGMATERIALINFO
    TLSContext *c=h->priv_data;
    SecPkgContext_KeyingMaterialInfo info={0};
    SecPkgContext_KeyingMaterial data={0};
    static const char label[]="EXTRACTOR-dtls_srtp";
    if(!c->have_context) return AVERROR(EINVAL);
    info.cbLabel=sizeof(label);
    info.pszLabel=(LPSTR)label;
    info.cbKeyingMaterial=size;
    SECURITY_STATUS status=SetContextAttributes(&c->ctxt_handle,SECPKG_ATTR_KEYING_MATERIAL_INFO,&info,sizeof(info));
    if(status!=SEC_E_OK) {
        av_log(h,AV_LOG_ERROR,"Setting keying material info failed: %lx\n",status);return AVERROR_EXTERNAL;
    }
    status=QueryContextAttributes(&c->ctxt_handle,SECPKG_ATTR_KEYING_MATERIAL,&data);
    if(status!=SEC_E_OK) {
        av_log(h,AV_LOG_ERROR,"Querying keying material failed: %lx\n",status);return AVERROR_EXTERNAL;
    }
    uint64_t result;
    bool ok=vive_url_schannel_keys(data.pbKeyingMaterial,data.cbKeyingMaterial,(uint8_t *)dst,size,AVERROR(ENOSPC),&result);
    FreeContextBuffer(data.pbKeyingMaterial);
    if(ok && (int)result==AVERROR(ENOSPC))
        av_log(h,AV_LOG_WARNING,"Keying material size mismatch: %ld > %zu\n",data.cbKeyingMaterial,size);
    return ok?(int)result:AVERROR_BUG;
#else
    return AVERROR(ENOSYS);
#endif
}
