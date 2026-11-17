/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_sftp.h>

typedef struct SFTPAddress {
    char host[1024],login[1024],split[1024],path[MAX_URL_SIZE];
    const char *user,*password;
    int port;
} SFTPAddress;

typedef struct SFTPOp {
    LIBSSHContext *s;
    SFTPAddress *src,*dst;
    ssh_key key;
    uint8_t *read;
    const uint8_t *write;
    int size;
    AVIODirEntry **next;
    sftp_attributes attr;
    uint64_t kind,permissions,atime,mtime;
} SFTPOp;

static void sftp_address(SFTPAddress *a,const char *url)
{
    av_url_split(NULL,0,a->login,sizeof(a->login),a->host,sizeof(a->host),&a->port,a->path,sizeof(a->path),url);
}

bool ff_vive_sftp_policy(uint64_t ref,uint64_t *port,uint64_t *timeout,uint64_t *empty,uint64_t *key,uint64_t *trunc)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;
    *port=op->src->port;*timeout=op->s->rw_timeout;*empty=!*op->src->path;
    *key=op->s->priv_key!=NULL;*trunc=!!op->s->trunc;
    return true;
}

bool ff_vive_sftp_credentials(uint64_t ref,uint64_t ua,uint64_t un,uint64_t pa,uint64_t pn)
{
    SFTPAddress *a=((SFTPOp *)(uintptr_t)ref)->src;
    memcpy(a->split,a->login,strlen(a->login)+1);
    a->split[ua+un]=0;a->split[pa+pn]=0;
    a->user=un?a->split+ua:NULL;a->password=pn?a->split+pa:NULL;
    return true;
}

bool ff_vive_sftp_setup(uint64_t ref,uint64_t stage,uint64_t value)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;
    LIBSSHContext *s=op->s;
    switch(stage) {
    case 0:strcpy(op->src->path,"/");return true;
    case 1:{
        int verbosity=SSH_LOG_NOLOG;
        if (!(s->session=ssh_new()))return false;
        ssh_options_set(s->session,SSH_OPTIONS_HOST,op->src->host);
        ssh_options_set(s->session,SSH_OPTIONS_LOG_VERBOSITY,&verbosity);
        return true;
    }
    case 2:{long micros=(long)value;ssh_options_set(s->session,SSH_OPTIONS_TIMEOUT_USEC,&micros);return true;}
    case 3:return ssh_options_parse_config(s->session,NULL)>=0;
    case 4:return ssh_connect(s->session)==SSH_OK;
    case 5:ssh_options_set(s->session,SSH_OPTIONS_USER,op->src->user);return true;
    case 6:return (s->sftp=sftp_new(s->session))!=NULL;
    case 7:return sftp_init(s->sftp)==SSH_OK;
    default:{unsigned port=(unsigned)value;ssh_options_set(s->session,SSH_OPTIONS_PORT,&port);return true;}
    }
}

bool ff_vive_sftp_auth(uint64_t ref,uint64_t stage,uint64_t *ok)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;ssh_session h=op->s->session;
    switch(stage) {
    case 0:*ok=ssh_userauth_none(h,NULL)==SSH_AUTH_SUCCESS;break;
    case 1:*ok=ssh_pki_import_privkey_file(op->s->priv_key,op->src->password,NULL,NULL,&op->key)==SSH_OK;break;
    case 2:*ok=ssh_userauth_publickey(h,NULL,op->key)==SSH_AUTH_SUCCESS;
           ssh_key_free(op->key);op->key=NULL;break;
    case 3:*ok=ssh_userauth_publickey_auto(h,NULL,op->src->password)==SSH_AUTH_SUCCESS;break;
    default:*ok=ssh_userauth_password(h,NULL,op->src->password)==SSH_AUTH_SUCCESS;break;
    }
    return true;
}

bool ff_vive_sftp_methods(uint64_t ref,uint64_t *key,uint64_t *pwd)
{
    int options=ssh_userauth_list(((SFTPOp *)(uintptr_t)ref)->s->session,NULL);
    *key=!!(options&SSH_AUTH_METHOD_PUBLICKEY);*pwd=!!(options&SSH_AUTH_METHOD_PASSWORD);return true;
}

bool ff_vive_sftp_release(uint64_t ref,uint64_t stage)
{
    LIBSSHContext *s=((SFTPOp *)(uintptr_t)ref)->s;
    switch(stage) {
    case 0:if(s->dir){sftp_closedir(s->dir);s->dir=NULL;}break;
    case 1:if(s->file){sftp_close(s->file);s->file=NULL;}break;
    case 2:if(s->sftp){sftp_free(s->sftp);s->sftp=NULL;}break;
    case 3:if(s->session){ssh_disconnect(s->session);ssh_free(s->session);s->session=NULL;}break;
    }
    return true;
}

bool ff_vive_sftp_error(uint64_t kind,uint64_t *status)
{
    static const int codes[]={AVERROR(ENOMEM),AVERROR(EACCES),AVERROR(EIO)};
    *status=codes[kind];return true;
}

bool ff_vive_sftp_note(uint64_t ref,uint64_t event)
{
    static const char *const messages[]={"SSH session creation failed","Could not parse the config file.","Connection failed",
        "Invalid key is provided.","Authentication successful with selected private key.","Authentication successful with auto selected key.",
        "Authentication successful with password.","Authentication failed.","SFTP session creation failed",
        "Error initializing sftp session","Error opening sftp file","Error opening sftp dir",
        "Error during seeking.","Seeking to negative position.","Read error.","Write error."};
    LIBSSHContext *s=((SFTPOp *)(uintptr_t)ref)->s;
    int level=event==1?AV_LOG_WARNING:event>=3&&event<=6?AV_LOG_DEBUG:AV_LOG_ERROR;
    if (event==2||(event>=8&&event<=11))
        av_log(s,level,"%s: %s\n",messages[event],ssh_get_error(s->session));
    else av_log(s,level,"%s\n",messages[event]);
    return true;
}

bool ff_vive_sftp_file_open(uint64_t ref,uint64_t access,uint64_t truncate,uint64_t *ok)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;
    static const int modes[]={O_RDONLY,O_CREAT|O_WRONLY,O_CREAT|O_RDWR};
    *ok=(op->s->file=sftp_open(op->s->sftp,op->src->path,modes[access]|(access&&truncate?O_TRUNC:0),0666))!=NULL;
    return true;
}

bool ff_vive_sftp_stat_size(uint64_t ref)
{
    LIBSSHContext *s=((SFTPOp *)(uintptr_t)ref)->s;sftp_attributes a=sftp_fstat(s->file);
    if (!a){av_log(s,AV_LOG_WARNING,"Cannot stat remote file.\n");s->filesize=-1;}
    else{s->filesize=a->size;sftp_attributes_free(a);}
    return true;
}

bool ff_vive_sftp_opendir(uint64_t ref,uint64_t *ok)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;
    *ok=(op->s->dir=sftp_opendir(op->s->sftp,op->src->path))!=NULL;return true;
}

bool ff_vive_sftp_target_type(uint64_t ref,uint64_t *status,uint64_t *kind)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;sftp_attributes a=sftp_stat(op->s->sftp,op->src->path);
    *status=a?0:AVERROR(sftp_get_error(op->s->sftp));*kind=a?a->type:0;
    if(a)sftp_attributes_free(a);return true;
}

bool ff_vive_sftp_modify(uint64_t ref,uint64_t action,uint64_t *status)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;sftp_session s=op->s->sftp;
    const char *path=op->src->path;
    int ret=action==0?sftp_unlink(s,path):action==1?sftp_rmdir(s,path):sftp_rename(s,path,op->dst->path);
    *status=ret<0?AVERROR(sftp_get_error(s)):0;return true;
}

bool ff_vive_sftp_sizes(uint64_t ref,uint64_t *size,uint64_t *at)
{
    LIBSSHContext *s=((SFTPOp *)(uintptr_t)ref)->s;*size=s->filesize;*at=sftp_tell64(s->file);return true;
}

bool ff_vive_sftp_resize(uint64_t ref,uint64_t length)
{
    ((SFTPOp *)(uintptr_t)ref)->s->filesize=length;return true;
}

bool ff_vive_sftp_seek(uint64_t ref,uint64_t offset,uint64_t *ok)
{
    *ok=sftp_seek64(((SFTPOp *)(uintptr_t)ref)->s->file,offset)==0;return true;
}

bool ff_vive_sftp_io(uint64_t ref,uint64_t writing,uint64_t *n)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;
    *n=writing?sftp_write(op->s->file,op->write,op->size):sftp_read(op->s->file,op->read,op->size);return true;
}

bool ff_vive_sftp_inspect(uint64_t ref,uint64_t *found,uint64_t *eof,uint64_t *skip)
{
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;
    if (op->attr)sftp_attributes_free(op->attr);
    sftp_attributes a=op->attr=sftp_readdir(op->s->sftp,op->s->dir);
    *found=a!=NULL;*eof=!a&&sftp_dir_eof(op->s->dir);*skip=0;
    return !a||vive_url_sftp_attr((const uint8_t *)a->name,strlen(a->name),a->type,a->permissions,a->atime,a->mtime,
                                 skip,&op->kind,&op->permissions,&op->atime,&op->mtime);
}

bool ff_vive_sftp_publish(uint64_t ref,uint64_t *ok)
{
    static const int types[]={AVIO_ENTRY_UNKNOWN,AVIO_ENTRY_FILE,AVIO_ENTRY_DIRECTORY,AVIO_ENTRY_SYMBOLIC_LINK};
    SFTPOp *op=(SFTPOp *)(uintptr_t)ref;sftp_attributes a=op->attr;
    AVIODirEntry *e=ff_alloc_dir_entry();
    if(e){
        e->name=av_strdup(a->name);
        if(!e->name)av_freep(&e);
    }
    if(e){
        e->type=types[op->kind];e->size=a->size;e->user_id=a->uid;e->group_id=a->gid;
        e->filemode=op->permissions;e->access_timestamp=op->atime;e->modification_timestamp=op->mtime;
    }
    *op->next=e;*ok=e!=NULL;return true;
}

static int sftp_operation(URLContext *h,SFTPAddress *src,SFTPAddress *dst,int flags,int kind)
{
    SFTPOp op={.s=h->priv_data,.src=src,.dst=dst};
    uint64_t rc;
    return vive_url_sftp_open((uintptr_t)&op,(uint8_t *)src->login,strlen(src->login),flags,AVIO_FLAG_READ,AVIO_FLAG_WRITE,kind,&rc)
           ?(int)rc:AVERROR_BUG;
}

static int libssh_open(URLContext *h,const char *name,int flags)
{
    SFTPAddress src;sftp_address(&src,name);return sftp_operation(h,&src,NULL,flags,0);
}

static int libssh_open_dir(URLContext *h)
{
    SFTPAddress src;sftp_address(&src,h->filename);return sftp_operation(h,&src,NULL,0,1);
}

static int libssh_delete(URLContext *h)
{
    SFTPAddress src;sftp_address(&src,h->filename);return sftp_operation(h,&src,NULL,0,2);
}

static int libssh_move(URLContext *h,URLContext *other)
{
    SFTPAddress src,dst;uint64_t same;
    sftp_address(&src,h->filename);sftp_address(&dst,other->filename);
    if (!vive_url_sftp_same((uint8_t *)src.host,strlen(src.host),(uint8_t *)dst.host,strlen(dst.host),
                            (uint8_t *)src.login,strlen(src.login),(uint8_t *)dst.login,strlen(dst.login),src.port,dst.port,&same))
        return AVERROR_BUG;
    return same?sftp_operation(h,&src,&dst,0,3):AVERROR(EINVAL);
}

static int64_t libssh_seek(URLContext *h,int64_t offset,int whence)
{
    SFTPOp op={.s=h->priv_data};uint64_t rc;
    return vive_url_sftp_seek((uintptr_t)&op,offset,whence,SEEK_SET,SEEK_CUR,SEEK_END,AVSEEK_SIZE,AVERROR(EIO),AVERROR(EINVAL),&rc)
           ?(int64_t)rc:AVERROR_BUG;
}

static int libssh_read(URLContext *h,uint8_t *out,int size)
{
    SFTPOp op={.s=h->priv_data,.read=out,.size=size};uint64_t rc;
    return vive_url_sftp_io((uintptr_t)&op,0,AVERROR(EIO),AVERROR_EOF,&rc)?(int)rc:AVERROR_BUG;
}

static int libssh_write(URLContext *h,const uint8_t *in,int size)
{
    SFTPOp op={.s=h->priv_data,.write=in,.size=size};uint64_t rc;
    return vive_url_sftp_io((uintptr_t)&op,1,AVERROR(EIO),AVERROR_EOF,&rc)?(int)rc:AVERROR_BUG;
}

static int libssh_read_dir(URLContext *h,AVIODirEntry **next)
{
    SFTPOp op={.s=h->priv_data,.next=next};uint64_t rc;
    *next=NULL;
    bool ok=vive_url_sftp_next((uintptr_t)&op,AVERROR(EIO),AVERROR(ENOMEM),&rc);
    if(op.attr)sftp_attributes_free(op.attr);
    return ok?(int)rc:AVERROR_BUG;
}

static int libssh_close(URLContext *h)
{
    SFTPOp op={.s=h->priv_data};
    return vive_url_sftp_close((uintptr_t)&op)?0:AVERROR_BUG;
}
#define libssh_close_dir libssh_close
