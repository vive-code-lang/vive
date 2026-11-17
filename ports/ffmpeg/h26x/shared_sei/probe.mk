shared_sei_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

shared-sei-probe: $(shared_sei_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(shared_sei_probe_source)" -o shared-sei-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) shared-sei-probe.o $(FF_EXTRALIBS))

shared-sei-probe-asan: $(shared_sei_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -fsanitize=address -fno-omit-frame-pointer -I. -I"$(SRC_PATH)" -c "$(shared_sei_probe_source)" -o shared-sei-probe-asan.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -fsanitize=address -fno-omit-frame-pointer -I. -I"$(SRC_PATH)" -c "$(SRC_PATH)/libavcodec/h2645_sei.c" -o shared-sei-adapter-asan.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) -fsanitize=address $(LD_O) shared-sei-probe-asan.o shared-sei-adapter-asan.o $(FF_EXTRALIBS))
