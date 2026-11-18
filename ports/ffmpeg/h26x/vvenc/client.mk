vve_client_dir := $(dir $(lastword $(MAKEFILE_LIST)))

$(VVENC_CLIENT): $(vve_client_dir)client.c $(vve_client_dir)oracle.c $(SRC_PATH)/libavcodec/libvvenc.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" '-DVVENC_SOURCE="$(SRC_PATH)/libavcodec/libvvenc.c"' -c "$<" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" $(FF_EXTRALIBS))
