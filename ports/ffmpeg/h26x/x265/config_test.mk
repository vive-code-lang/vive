x265_cfg_test_dir := $(dir $(lastword $(MAKEFILE_LIST)))
X265_WRAPPER_SOURCE ?= $(abspath $(SRC_PATH)/libavcodec/libx265.c)

x265-config-client: $(x265_cfg_test_dir)config_test.c $(X265_WRAPPER_SOURCE) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" $(X265_CONFIG_INCLUDES) '-DX265_WRAPPER_SOURCE="$(X265_WRAPPER_SOURCE)"' -c "$<" -o x265-config-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) x265-config-client.o $(X265_CONFIG_OBJECTS) $(FF_EXTRALIBS))
