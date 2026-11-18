/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <jni.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/jni.h"

extern int ff_android_cli_main(int argc, char **argv);

/* An Android application already owns a Binder pool. Re-running the shell CLI's
 * pool initialization inside ART aborts on API 35 when it requests fewer threads. */
void __wrap_android_binder_threadpool_init_if_required(void) {}

JNIEXPORT jint JNICALL Java_org_vive_ffmpeg_mediacodec_Probe_cli(JNIEnv *env, jclass type, jobjectArray args)
{
    JavaVM *vm;
    (*env)->GetJavaVM(env, &vm);
    av_jni_set_java_vm(vm, NULL);
    int n = (*env)->GetArrayLength(env, args);
    char **argv = calloc(n + 1, sizeof(*argv));
    for (int i = 0; i < n; ++i) {
        jstring arg = (*env)->GetObjectArrayElement(env, args, i);
        const char *s = (*env)->GetStringUTFChars(env, arg, NULL);
        argv[i] = strdup(s);
        (*env)->ReleaseStringUTFChars(env, arg, s);
        (*env)->DeleteLocalRef(env, arg);
    }
    int result = ff_android_cli_main(n, argv);
    for (int i = 0; i < n; ++i) free(argv[i]);
    free(argv);
    return result;
}
