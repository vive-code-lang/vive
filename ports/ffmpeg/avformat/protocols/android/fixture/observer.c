/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fcntl.h>
#include <inttypes.h>
#include <jni.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/jni.h"
#include "libavformat/url.h"
#include "libavutil/bprint.h"
#include "libavutil/log.h"

#define CONTENT "content://org.vive.ffmpeg.content.files/"
extern int ff_android_cli_main(int argc,char **argv);

static int open_url(URLContext **h,const char *name,int flags)
{
    char uri[256];
    snprintf(uri,sizeof(uri),CONTENT "%s",name);
    return ffurl_open_whitelist(h,uri,flags,NULL,NULL,NULL,NULL,NULL);
}

static void read_url(AVBPrint *trace,const char *name)
{
    URLContext *h=NULL;
    uint8_t buf[4];
    int ret=open_url(&h,name,AVIO_FLAG_READ);
    av_bprintf(trace," %s=%d",name,ret);
    if (ret<0) return;
    int fd=ffurl_get_file_handle(h),n=ffurl_read_complete(h,buf,sizeof(buf));
    av_bprintf(trace,",stream:%d,fd:%d,read:%d",h->is_streamed,fcntl(fd,F_GETFD)>=0,n);
    for (int i=0;i<n;i++) av_bprintf(trace,".%02x",buf[i]);
    int64_t off=ffurl_seek(h,3,SEEK_SET);
    av_bprintf(trace,",seek:%"PRId64,off);
    if (off>=0) {
        n=ffurl_read(h,buf,1);
        av_bprintf(trace,",next:%d.%02x",n,buf[0]);
    } else av_bprintf(trace,",end:%d",ffurl_read(h,buf,sizeof(buf)));
    ret=ffurl_closep(&h);
    av_bprintf(trace,",close:%d,closed:%d",ret,fcntl(fd,F_GETFD)<0);
}

static void api(AVBPrint *trace)
{
    URLContext *h=NULL;
    read_url(trace,"source");read_url(trace,"pipe");
    read_url(trace,"missing");read_url(trace,"unavailable");
    int ret=open_url(&h,"sink",AVIO_FLAG_WRITE);
    uint8_t bytes[]={85,0,255};
    av_bprintf(trace," write=%d",ret);
    if (ret>=0) {
        av_bprintf(trace,",bytes:%d",ffurl_write(h,bytes,sizeof(bytes)));
        ffurl_closep(&h);
    }
    ret=open_url(&h,"source",AVIO_FLAG_READ_WRITE);
    av_bprintf(trace," rw=%d",ret);
    if (ret>=0) {
        off_t start=ffurl_seek(h,2,SEEK_SET);
        int n=ffurl_write(h,bytes,1);
        ffurl_seek(h,start,SEEK_SET);
        int m=ffurl_read(h,bytes,1);
        av_bprintf(trace,",bytes:%d.%d.%02x",n,m,bytes[0]);
        ffurl_closep(&h);
    }
}

static int cli(const char *dir,int write)
{
    char path[512];
    snprintf(path,sizeof(path),"%s/%s",dir,write?"source":"output");
    char *args[]={"ffmpeg","-nostdin","-v","quiet","-y","-f","data","-i",
        write?path:CONTENT "source","-map","0","-c","copy","-f","data",write?CONTENT "sink":path,NULL};
    return ff_android_cli_main(sizeof(args)/sizeof(args[0])-1,args);
}

JNIEXPORT jstring JNICALL Java_org_vive_ffmpeg_content_Probe_observe(JNIEnv *env,jclass cl,jobject ctx,
                                                                     jstring action,jstring path)
{
    const char *op=(*env)->GetStringUTFChars(env,action,NULL),*dir=(*env)->GetStringUTFChars(env,path,NULL);
    JavaVM *vm=NULL;URLContext *h=NULL;
    AVBPrint trace;
    av_bprint_init(&trace,1,AV_BPRINT_SIZE_UNLIMITED);
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(op,"api"))
        av_bprintf(&trace,"no_vm=%d",open_url(&h,"source",AVIO_FLAG_READ));
    (*env)->GetJavaVM(env,&vm);av_jni_set_java_vm(vm,NULL);
    if (!strcmp(op,"api"))
        av_bprintf(&trace," no_context=%d",open_url(&h,"source",AVIO_FLAG_READ));
    jobject global=(*env)->NewGlobalRef(env,ctx);
    av_jni_set_android_app_ctx(global,NULL);
    if (!strcmp(op,"api")) api(&trace);
    else av_bprintf(&trace,"cli=%d",cli(dir,!strcmp(op,"cli-write")));
    jstring result=(*env)->NewStringUTF(env,trace.str);
    av_bprint_finalize(&trace,NULL);
    (*env)->ReleaseStringUTFChars(env,action,op);(*env)->ReleaseStringUTFChars(env,path,dir);
    return result;
}
