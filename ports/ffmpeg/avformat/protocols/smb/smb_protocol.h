/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_smb.h>

typedef struct SMBOp {
    URLContext *h;
    LIBSMBContext *s;
    const char *src,*dst;
    const uint8_t *data;
    uint8_t *out;
    int count;
    struct smbc_dirent *entry;
    AVIODirEntry **result;
} SMBOp;

bool ff_vive_smb_options(uint64_t ref,uint64_t *timeout,uint64_t *group,uint64_t *trunc)
{
    LIBSMBContext *s=((SMBOp *)(uintptr_t)ref)->s;
    *timeout=s->timeout;*group=s->workgroup!=NULL;*trunc=!!s->trunc;return true;
}

bool ff_vive_smb_context(uint64_t ref,uint64_t op,uint64_t arg,uint64_t *status)
{
    SMBOp *task=(SMBOp *)(uintptr_t)ref;LIBSMBContext *s=task->s;
    int ret=0;
    switch(op) {
    case 0:s->filesize=-1;
        s->ctx=smbc_new_context();if (!s->ctx)ret=AVERROR(errno);
        break;
    case 1:smbc_setOptionUserData(s->ctx,task->h);
        smbc_setFunctionAuthDataWithContext(s->ctx,libsmbc_get_auth_data);
        if (!smbc_init_context(s->ctx))ret=AVERROR(errno);
        break;
    case 2:smbc_setTimeout(s->ctx,(int)arg);break;
    case 3:smbc_setWorkgroup(s->ctx,s->workgroup);break;
    }
    *status=ret;return true;
}

bool ff_vive_smb_release(uint64_t ref,uint64_t part)
{
    LIBSMBContext *s=((SMBOp *)(uintptr_t)ref)->s;
    if (part==0&&s->dir) {smbc_getFunctionClosedir(s->ctx)(s->ctx,s->dir);s->dir=NULL;}
    if (part==1&&s->file) {smbc_getFunctionClose(s->ctx)(s->ctx,s->file);s->file=NULL;}
    if (part==2&&s->ctx) {smbc_free_context(s->ctx,1);s->ctx=NULL;}
    return true;
}

bool ff_vive_smb_file(uint64_t ref,uint64_t mode,uint64_t truncate,uint64_t *status)
{
    static const int flags[]={O_RDONLY,O_CREAT|O_WRONLY,O_CREAT|O_RDWR};
    SMBOp *op=(SMBOp *)(uintptr_t)ref;LIBSMBContext *s=op->s;
    s->file=smbc_getFunctionOpen(s->ctx)(s->ctx,op->src,flags[mode]|(mode&&truncate?O_TRUNC:0),0666);
    *status=s->file?0:AVERROR(errno);return true;
}

bool ff_vive_smb_update_stat(uint64_t ref)
{
    SMBOp *op=(SMBOp *)(uintptr_t)ref;LIBSMBContext *s=op->s;struct stat st;
    if (smbc_getFunctionFstat(s->ctx)(s->ctx,s->file,&st)<0)
        av_log(op->h,AV_LOG_WARNING,"Cannot stat file: %s\n",strerror(errno));
    else s->filesize=st.st_size;
    return true;
}

bool ff_vive_smb_dir_open(uint64_t ref,uint64_t *status)
{
    SMBOp *op=(SMBOp *)(uintptr_t)ref;LIBSMBContext *s=op->s;
    s->dir=smbc_getFunctionOpendir(s->ctx)(s->ctx,op->src);
    *status=s->dir?0:AVERROR(errno);return true;
}

bool ff_vive_smb_target(uint64_t ref,uint64_t *status,uint64_t *directory)
{
    SMBOp *op=(SMBOp *)(uintptr_t)ref;SMBCCTX *ctx=op->s->ctx;struct stat st;
    int ret=smbc_getFunctionStat(ctx)(ctx,op->src,&st);
    *status=ret<0?AVERROR(errno):0;*directory=ret==0&&S_ISDIR(st.st_mode);return true;
}

bool ff_vive_smb_change(uint64_t ref,uint64_t which,uint64_t *status)
{
    SMBOp *op=(SMBOp *)(uintptr_t)ref;SMBCCTX *ctx=op->s->ctx;
    int ret=which==2?smbc_getFunctionRename(ctx)(ctx,op->src,ctx,op->dst):
            which==1?smbc_getFunctionRmdir(ctx)(ctx,op->src):smbc_getFunctionUnlink(ctx)(ctx,op->src);
    *status=ret<0?AVERROR(errno):ret;return true;
}

bool ff_vive_smb_notice(uint64_t ref,uint64_t event,uint64_t code)
{
    static const char *const messages[]={"Cannot create context","Cannot initialize context","File open failed","Error opening dir",
                                         "Error during seeking: filesize is unknown.","Error during seeking","Read error","Write error"};
    SMBOp *op=(SMBOp *)(uintptr_t)ref;
    if(event==4)av_log(op->h,AV_LOG_ERROR,"%s\n",messages[event]);
    else av_log(op->h,AV_LOG_ERROR,"%s: %s\n",messages[event],strerror(AVUNERROR((int)code)));
    return true;
}

bool ff_vive_smb_io(uint64_t ref,uint64_t writing,uint64_t *n)
{
    SMBOp *op=(SMBOp *)(uintptr_t)ref;LIBSMBContext *s=op->s;
    ssize_t ret=writing?smbc_getFunctionWrite(s->ctx)(s->ctx,s->file,op->data,op->count):
                         smbc_getFunctionRead(s->ctx)(s->ctx,s->file,op->out,op->count);
    *n=ret<0?AVERROR(errno):ret;return true;
}

bool ff_vive_smb_sizes(uint64_t ref,uint64_t *size,uint64_t *at)
{
    LIBSMBContext *s=((SMBOp *)(uintptr_t)ref)->s;*size=s->filesize;*at=smbc_getFunctionLseek(s->ctx)(s->ctx,s->file,0,SEEK_CUR);return true;
}

bool ff_vive_smb_grow(uint64_t ref,uint64_t size) { ((SMBOp *)(uintptr_t)ref)->s->filesize=size;return true; }

bool ff_vive_smb_seek(uint64_t ref,uint64_t offset,uint64_t origin,uint64_t *out)
{
    LIBSMBContext *s=((SMBOp *)(uintptr_t)ref)->s;off_t ret=smbc_getFunctionLseek(s->ctx)(s->ctx,s->file,(off_t)offset,(int)origin);
    *out=ret<0?AVERROR(errno):ret;return true;
}

bool ff_vive_smb_next(uint64_t ref,uint64_t *exists,uint64_t *skip,uint64_t *kind)
{
    SMBOp *op=(SMBOp *)(uintptr_t)ref;LIBSMBContext *s=op->s;
    op->entry=smbc_getFunctionReaddir(s->ctx)(s->ctx,s->dir);
    *exists=op->entry!=NULL;*skip=0;*kind=0;
    return !*exists||vive_url_smb_entry((const uint8_t *)op->entry->name,strlen(op->entry->name),op->entry->smbc_type,skip,kind);
}

bool ff_vive_smb_entry(uint64_t ref,uint64_t form,uint64_t *ok)
{
    static const int types[]={AVIO_ENTRY_UNKNOWN,AVIO_ENTRY_FILE,AVIO_ENTRY_DIRECTORY,AVIO_ENTRY_SHARE,AVIO_ENTRY_SERVER,AVIO_ENTRY_WORKGROUP};
    SMBOp *op=(SMBOp *)(uintptr_t)ref;SMBCCTX *ctx=op->s->ctx;AVIODirEntry *e=ff_alloc_dir_entry();
    if (e) {e->name=av_strdup(op->entry->name);if(!e->name)av_freep(&e);}
    *op->result=e;*ok=e!=NULL;
    if (!e)return true;
    e->type=types[form];
    char *url=av_append_path_component(op->h->filename,e->name);
    struct stat st;
    if (url && smbc_getFunctionStat(ctx)(ctx,url,&st)==0) {
        uint64_t mode,a,m,c;
        if (!vive_url_smb_attributes(st.st_mode,st.st_atime,st.st_mtime,st.st_ctime,&mode,&a,&m,&c)) {
            av_free(url);avio_free_directory_entry(op->result);return false;
        }
        e->user_id=st.st_uid;e->group_id=st.st_gid;e->size=st.st_size;e->filemode=mode;
        e->access_timestamp=a;e->modification_timestamp=m;e->status_change_timestamp=c;
    }
    av_free(url);return true;
}

static int smb_operation(URLContext *h,const char *url,const char *dst,int flags,int kind)
{
    SMBOp op={.h=h,.s=h->priv_data,.src=url,.dst=dst};uint64_t status;
    return vive_url_smb_open((uintptr_t)&op,flags,AVIO_FLAG_READ,AVIO_FLAG_WRITE,kind,&status)?(int)status:AVERROR_BUG;
}

static int libsmbc_open(URLContext *h,const char *url,int flags) { return smb_operation(h,url,NULL,flags,0); }
static int libsmbc_open_dir(URLContext *h) { return smb_operation(h,h->filename,NULL,0,1); }
static int libsmbc_delete(URLContext *h) { return smb_operation(h,h->filename,NULL,0,2); }
static int libsmbc_move(URLContext *h,URLContext *dst) { return smb_operation(h,h->filename,dst->filename,0,3); }

static int libsmbc_close(URLContext *h)
{
    SMBOp op={.h=h,.s=h->priv_data};return vive_url_smb_close((uintptr_t)&op)?0:AVERROR_BUG;
}
#define libsmbc_close_dir libsmbc_close

static int64_t libsmbc_seek(URLContext *h,int64_t offset,int whence)
{
    SMBOp op={.h=h,.s=h->priv_data};uint64_t status;
    return vive_url_smb_seek((uintptr_t)&op,offset,whence,AVSEEK_SIZE,AVERROR(EIO),&status)?(int64_t)status:AVERROR_BUG;
}

static int libsmbc_read(URLContext *h,uint8_t *buf,int size)
{
    SMBOp op={.h=h,.s=h->priv_data,.out=buf,.count=size};uint64_t status;
    return vive_url_smb_io((uintptr_t)&op,0,AVERROR_EOF,&status)?(int)status:AVERROR_BUG;
}

static int libsmbc_write(URLContext *h,const uint8_t *buf,int size)
{
    SMBOp op={.h=h,.s=h->priv_data,.data=buf,.count=size};uint64_t status;
    return vive_url_smb_io((uintptr_t)&op,1,AVERROR_EOF,&status)?(int)status:AVERROR_BUG;
}

static int libsmbc_read_dir(URLContext *h,AVIODirEntry **next)
{
    SMBOp op={.h=h,.s=h->priv_data,.result=next};uint64_t status;
    *next=NULL;
    return vive_url_smb_next((uintptr_t)&op,AVERROR(ENOMEM),&status)?(int)status:AVERROR_BUG;
}
