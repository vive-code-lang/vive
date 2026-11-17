/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_android.h>

typedef struct ContentOp {
    URLContext *h;
    const char *url;
    JNIEnv *env;
    JFields fields;
    jobject context, local[5];
} ContentOp;

bool ff_vive_android_env(uint64_t ref)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    op->env=ff_jni_get_env(op->h->priv_data);
    return op->env!=NULL;
}

bool ff_vive_android_bindings(uint64_t ref,uint64_t *status)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    *status=ff_jni_init_jfields(op->env,&op->fields,jfields_mapping,0,op->h->priv_data);
    return true;
}

bool ff_vive_android_application(uint64_t ref)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    op->context=av_jni_get_android_app_ctx();
    return op->context!=NULL;
}

bool ff_vive_android_string(uint64_t ref,uint64_t field,uint64_t mode)
{
    static const char *const modes[]={"r","w","rw"};
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    op->local[field]=ff_jni_utf_chars_to_jstring(op->env,field?modes[mode]:op->url,op->h->priv_data);
    return op->local[field]!=NULL;
}

bool ff_vive_android_method(uint64_t ref,uint64_t part,uint64_t *status)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    JNIEnv *env=op->env;
    JFields *f=&op->fields;
    switch (part) {
    case 0:op->local[2]=(*env)->CallStaticObjectMethod(env,f->uri_class,f->parse_id,op->local[0]);break;
    case 1:op->local[3]=(*env)->CallObjectMethod(env,op->context,f->get_content_resolver_id);break;
    case 2:op->local[4]=(*env)->CallObjectMethod(env,op->local[3],f->open_file_descriptor_id,op->local[2],op->local[1]);break;
    }
    *status=ff_jni_exception_check(env,1,op->h->priv_data);
    return true;
}

bool ff_vive_android_descriptor(uint64_t ref,uint64_t *present)
{
    *present=((ContentOp *)(uintptr_t)ref)->local[4]!=NULL;
    return true;
}

bool ff_vive_android_detach(uint64_t ref,uint64_t *status,uint64_t *fd)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    *fd=(*op->env)->CallIntMethod(op->env,op->local[4],op->fields.detach_fd_id);
    *status=ff_jni_exception_check(op->env,1,op->h->priv_data);
    return true;
}

bool ff_vive_android_stat(uint64_t ref,uint64_t fd,uint64_t *status,uint64_t *seekable)
{
    struct stat st;
    int ret=fstat((int)fd,&st);
    *status=ret<0?AVERROR(errno):0;
    *seekable=ret==0&&(S_ISREG(st.st_mode)||S_ISBLK(st.st_mode));
    return true;
}

bool ff_vive_android_close(uint64_t fd) { close((int)fd); return true; }

bool ff_vive_android_publish(uint64_t ref,uint64_t fd,uint64_t seekable)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    ((FileContext *)op->h->priv_data)->fd=(int)fd;
    op->h->is_streamed=!seekable;
    return true;
}

bool ff_vive_android_release(uint64_t ref)
{
    ContentOp *op=(ContentOp *)(uintptr_t)ref;
    for (int i=0;i<FF_ARRAY_ELEMS(op->local);i++)
        (*op->env)->DeleteLocalRef(op->env,op->local[i]);
    ff_jni_reset_jfields(op->env,&op->fields,jfields_mapping,0,op->h->priv_data);
    return true;
}

bool ff_vive_android_notice(uint64_t ref,uint64_t event)
{
    static const char *const msg[]={"failed to initialize jni fields","application context is not set","file descriptor is null"};
    av_log(((ContentOp *)(uintptr_t)ref)->h->priv_data,AV_LOG_ERROR,"%s\n",msg[event]);
    return true;
}

static int android_content_open(URLContext *h,const char *filename,int flags)
{
    ContentOp op={.h=h,.url=filename};
    uint64_t mode,status;
    return vive_url_android_mode(flags,AVIO_FLAG_READ,AVIO_FLAG_WRITE,&mode) &&
           vive_url_android_open((uintptr_t)&op,mode,AVERROR(EINVAL),AVERROR_EXTERNAL,&status)?(int)status:AVERROR_BUG;
}
