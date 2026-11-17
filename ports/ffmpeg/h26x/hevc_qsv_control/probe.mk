qhc_source := $(dir $(lastword $(MAKEFILE_LIST)))control_probe.c

qhc-probe: $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec \
	    -DQHC_CHECKED=$(QHC_CHECKED) -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" \
	    -I"$(QHC_SDK)" -I"$(QHC_TMP)" -I"$(QHC_LINK)" -c "$(qhc_source)" -o "$(QHC_TMP)/probe.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) -o "$(QHC_TMP)/probe" "$(QHC_TMP)/probe.o" $(QHC_ARCHIVE) $(FF_EXTRALIBS))
.PHONY: qhc-probe
