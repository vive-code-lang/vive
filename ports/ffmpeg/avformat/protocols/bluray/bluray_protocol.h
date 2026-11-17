/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_bluray.h>
typedef struct BlurayOp {
    URLContext *h;
    BlurayContext *c;
    const char *uri;
    uint8_t *dst;
    int size;
} BlurayOp;

bool ff_vive_bd_open(uint64_t ref,uint64_t at)
{
    BlurayOp *op=(BlurayOp *)(uintptr_t)ref;
    return (op->c->bd=bd_open(op->uri+at,NULL))!=NULL;
}

bool ff_vive_bd_info(uint64_t ref,uint64_t *available,uint64_t *features)
{
    const BLURAY_DISC_INFO *p=bd_get_disc_info(((BlurayOp *)(uintptr_t)ref)->c->bd);
    *available=p!=NULL;
    *features=p?((p->bluray_detected?1:0)|(p->aacs_detected?2:0)|(p->aacs_handled?4:0)|
                 (p->libaacs_detected?8:0)|(p->bdplus_detected?16:0)|(p->bdplus_handled?32:0)):0;
    return true;
}

bool ff_vive_bd_count(uint64_t ref,uint64_t seconds,uint64_t *count)
{
    *count=bd_get_titles(((BlurayOp *)(uintptr_t)ref)->c->bd,TITLES_RELEVANT,(unsigned)seconds);
    return true;
}

bool ff_vive_bd_title(uint64_t ref,uint64_t index,uint64_t *exists,uint64_t *number,uint64_t *ticks)
{
    BLURAY_TITLE_INFO *p=bd_get_title_info(((BlurayOp *)(uintptr_t)ref)->c->bd,index,0);
    *exists=p!=NULL;*number=p?p->playlist:0;*ticks=p?p->duration:0;
    if (p)bd_free_title_info(p);
    return true;
}

bool ff_vive_bd_select(uint64_t ref,uint64_t chosen)
{
    BlurayContext *c=((BlurayOp *)(uintptr_t)ref)->c;
    c->playlist=(int)chosen;return bd_select_playlist(c->bd,c->playlist)>0;
}

bool ff_vive_bd_angle(uint64_t ref,uint64_t angle)
{
    bd_select_angle(((BlurayOp *)(uintptr_t)ref)->c->bd,(unsigned)angle);return true;
}

bool ff_vive_bd_chapter(uint64_t ref,uint64_t chapter)
{
    bd_seek_chapter(((BlurayOp *)(uintptr_t)ref)->c->bd,(unsigned)chapter);return true;
}

bool ff_vive_bd_close(uint64_t ref)
{
    BlurayContext *c=((BlurayOp *)(uintptr_t)ref)->c;
    if(c->bd)bd_close(c->bd);
    c->bd=NULL;return true;
}

bool ff_vive_bd_notice(uint64_t ref,uint64_t event,uint64_t value,uint64_t extra)
{
    URLContext *h=((BlurayOp *)(uintptr_t)ref)->h;
    static const char *const errors[]={"bd_open() failed","bd_get_disc_info() failed","BluRay disc not detected",
        "Media stream encrypted with AACS, install and configure libaacs","Your libaacs can't decrypt this media","Unable to decrypt BD+ encrypted media"};
    if (event<6)av_log(h,AV_LOG_ERROR,"%s\n",errors[event]);
    else if (event==6)av_log(h,AV_LOG_INFO,"%d usable playlists:\n",(int)value);
    else if (event==7) {
        int secs=(int)(extra/90000);
        av_log(h,AV_LOG_INFO,"playlist %05d.mpls (%d:%02d:%02d)\n",(int)value,secs/3600,secs%3600/60,secs%60);
    } else if(event==8)av_log(h,AV_LOG_INFO,"selected %05d.mpls\n",(int)value);
    else if(event==9)av_log(h,AV_LOG_ERROR,"bd_select_playlist(%05d.mpls) failed\n",(int)value);
    else av_log(h,AV_LOG_ERROR,"Unsupported whence operation %d\n",(int)value);
    return true;
}

bool ff_vive_bd_read(uint64_t ref,uint64_t *count)
{
    BlurayOp *op=(BlurayOp *)(uintptr_t)ref;*count=bd_read(op->c->bd,op->dst,op->size);return true;
}

bool ff_vive_bd_position(uint64_t ref,uint64_t size,uint64_t *pos)
{
    BLURAY *bd=((BlurayOp *)(uintptr_t)ref)->c->bd;
    *pos=size?bd_get_title_size(bd):bd_tell(bd);return true;
}

bool ff_vive_bd_seek(uint64_t ref,uint64_t target,uint64_t *pos)
{
    *pos=bd_seek(((BlurayOp *)(uintptr_t)ref)->c->bd,target);return true;
}

static int bluray_open(URLContext *h,const char *uri,int flags)
{
    BlurayOp op={.h=h,.c=h->priv_data,.uri=uri};uint64_t offset,status;
    return vive_url_bd_path((const uint8_t *)uri,strlen(uri),&offset)&&
           vive_url_bd_open((uintptr_t)&op,offset,op.c->playlist,op.c->angle,op.c->chapter,AVERROR(EIO),&status)?(int)status:AVERROR_BUG;
}

static int bluray_close(URLContext *h)
{
    BlurayOp op={.h=h,.c=h->priv_data};ff_vive_bd_close((uintptr_t)&op);return 0;
}

static int bluray_read(URLContext *h,uint8_t *buf,int size)
{
    BlurayOp op={.h=h,.c=h->priv_data,.dst=buf,.size=size};uint64_t status;
    return vive_url_bd_read((uintptr_t)&op,op.c&&op.c->bd,AVERROR(EFAULT),AVERROR_EOF,&status)?(int)status:AVERROR_BUG;
}

static int64_t bluray_seek(URLContext *h,int64_t offset,int whence)
{
    BlurayOp op={.h=h,.c=h->priv_data};uint64_t status;
    return vive_url_bd_seek((uintptr_t)&op,op.c&&op.c->bd,offset,whence,SEEK_SET,SEEK_CUR,SEEK_END,AVSEEK_SIZE,
                            AVERROR(EINVAL),AVERROR(EFAULT),&status)?(int64_t)status:AVERROR_BUG;
}
