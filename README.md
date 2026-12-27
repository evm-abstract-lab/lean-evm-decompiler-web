# Lean EVM 反编译器网页

独立的 Lean HTTP 服务和浏览器阅读器。反编译算法、HIR、正式文本、证书和来源映射均由 [lean-evm-decompiler](https://github.com/evm-abstract-lab/lean-evm-decompiler) 生成。Lake 在 [lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json) 中固定依赖版本。

## 本机运行

使用 [lean-toolchain](lean-toolchain) 指定的 Lean 版本。运行下列命令后，直接打开 [返回 1 的字节码示例](http://127.0.0.1:8787/decompiler?source=0x60015f5260205ff3) 即可试用，不需要连接节点。网页资源编译进二进制文件，修改 [web](web) 后需要重新构建并重启。

```sh
lake build
.lake/build/bin/decompile-web
```

[首页](http://127.0.0.1:8787/) 默认查询主网 WETH9。按地址查询时，服务用系统的 `curl` 调用以太坊主网远程过程调用接口（JSON-RPC），默认节点为 `http://127.0.0.1:8545`。可通过 `ETH_RPC_URL` 指定其他节点，命令行接受监听 IPv4 地址和端口。

```sh
ETH_RPC_URL=http://127.0.0.1:8545 .lake/build/bin/decompile-web 127.0.0.1 8787
```

## 高级语言与来源

在「运行时字节码」中粘贴十六进制代码，或在地址查询结果下点击「查看同一区块的高级语言与来源」。地址查询先获取规范区块头，再以同一区块哈希和 `requireCanonical` 读取代码。若区块失效、原始字节或哈希不符，页面停止关联。

试用 [计算 3 + 2](http://127.0.0.1:8787/decompiler?source=0x60026003015f5360015ff3)。默认显示生成器的 `formal.reading`。

```text
return pack_bytes<uint8>((3 + 2))
```

[直接读取写入值的末两字节](http://127.0.0.1:8787/decompiler?source=0x346040526002605efd) 会显示下列经过证明的值表达式。

```text
revert slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 30, 2)
```

长程序中的 `mut buffer = hex""` 声明共享字节构造器。`overlay` 表达式直接给出旧值、起点和新字节。`buffer.view` 表示调用或日志在执行时使用的区间。正文默认占满宽度并保持原始行，长行可横向滚动。「自动换行」或 Alt+Z 在两种排版间切换。「来源」或 Alt+J 开关下方的指令抽屉，正文位置会保留。全屏时仍可使用这些控件。按 Esc 依次关闭语义卡、来源和全屏。

WETH9 的 `symbol()` 使用 `storage.bytes_length(evm.sload(1))` 表示字符串长度，`abi.dynamic_size(n)` 加上长度字和填充。Router02 的 `revert abi.error_copy(buffer, ascii"…")` 保留原有尾字节，`abi.error_words` 将消息按完整字写入。两者都按实际重读的游标计算返回窗口。

连续变量 `x3..x6` 包含首尾四个位置。`set x3..x6 = x7..x10` 表示按编号递增依次赋值，`uint256*4` 表示四个结果。正文中的单次引用可以展开到使用处。点击表达式能定位原指令，切换资源视图后会保留当前位置和当前选择。

点击「展开资源」查看同一程序的完整正式文本 `formal.text`。文件头指定执行上下文，`@gas` 中的各项按原执行顺序生效。`@inline` 标出计算发生的位置，`@use` 取用该局部值，`@frame` 记录错误帧各步骤的费用。浏览器按这些标记重放正文和源码区间，拒绝缺失、重复使用或跨行越界的引用。折叠只影响阅读，导出的 `.evm` 文件始终保留全部检查点和原始换行。完整 JSON 下载保留 Lean 输出的原始产物，省去 HTTP 计时外层，避免浏览器重写大整数。

- 点击返回值，在下方查看高层中间表示（HIR）指令、反汇编和原始字节。上例会关联程序计数器（PC）为 4 的 `ADD`。值的保守来源覆盖整个结果，尚未细分到每个子表达式。
- 点击 HIR、指令或任一原始字节，反向查看关联的高级位置。通过下方的关系筛选器选择直接操作、数据依赖或资源检查点。点击「查看对应 HIR 与证书行」查看记录。
- 位置采用左闭右开的 UTF-8 字节区间。阅读正文和完整文件各有独立的区间。展开资源后，各项费用可单独定位。表格按物理指令分行，`PUSH` 的立即数保留在同一行。完整 HIR 的每个字节槽都保存在下载的 JSON 中。

**保证范围**　正式产物采用 Osaka。默认 `evm64` 要求新调用的入口 gas 小于 2⁶⁴。选择「gas 不限」会在同一份输入上重建 `unrestricted` 版本。用地址查询时沿用先前的区块哈希。两种策略都保留逐步扣费和全部输入的语义证明。「已认证」对应固定提交的生产入口返回 `formal.status = certified`。浏览器检查输入、文本投影和引用范围，没有在浏览器内运行 Lean 内核。静态来源用于导航，保守关联可能包含额外来源，页面单独显示其状态。可重放的映射仍需与行为正确性分开验收。

[截断的 PUSH2](http://127.0.0.1:8787/decompiler?source=0x61ab) 只有两个真实字节。Osaka 给缺失的立即数补零，随后越过代码末尾并正常停止。页面显示 `stop`，展开资源可以看到这条 PUSH 的 3 gas。来源只指向真实的两个字节。

[缺少调用参数的示例](http://127.0.0.1:8787/decompiler?source=0xf1) 会保留 HIR、反汇编和原始字节，显示 `hir-only` 原因和 PC，并禁用正式文本导出。调用失败时仍可能有可观察的尝试事件，普通的栈下溢规则不足以验证此例。

[Router02](http://127.0.0.1:8787/decompiler?example=router02) 和 [WETH9](http://127.0.0.1:8787/decompiler?example=weth9) 使用固定核心提交中的测试字节码，不需要连接节点。原始字节码通过 POST 上传，不受地址栏长度限制。页面的产物生成耗时由后端测量，浏览器解析 JSON 和排版另需时间。

大程序会优先打开一个入口分支。用「范围」切换选择器、主程序、纯函数和共享分支，用「全文」回到完整程序。入口节选可能省略共同的前置检查或后续处理。下载文件始终包含所有分支。

- 点 `f7` 这样的编号查看函数定义。菜单列出调用位置。条件选择函数会显示比较式。提取错误消息后，「操作定位」会同时显示回滚和函数体中的可读消息。
- 点带下划线的分支编号查看后续代码。也可以从菜单回到传入该分支的位置。「沿用 x1..x3」表示该分支保留这三个值，只更新其余需要传递的变量。每个跳转都对应产物中的字节区间。
- 同一个条件函数内部可以有局部绑定和下一次条件判断。在选中的分支中才会执行对应计算。若函数要读取入口缓冲区，它的第一个形参是 `bytes`。
- 「转发调用返回数据」对应 `slice(x1, 0, x0)`。调用方先读取长度和当前子调用的结果。不同位置可以共用切片及其价格。最终的正常返回或回滚保留在各自的调用点。
- 相邻的 `GAS` 和消息调用可以写成 `evm.call_into(evm.gas(), …)`。点内层表达式能看到取值指令，外层调用有独立的来源。

### 悬停查语义

将鼠标放在高级语言正文或完整文本里的具体词上，可以查看说明、形式规则、示例和当前语言版本的 Lean 定义。触屏可以轻点。键盘使用 F2 打开词条，左右方向键切换，Esc 关闭。点击代码仍能定位来源，提示不会进入复制或下载的文本。

把鼠标停在 `x7` 这样的局部变量上或轻点变量，即可查看声明和行号。使用键盘时，选中变量再按 F2。点「查看声明」跳转，再点「回到引用」返回。同一声明的其他引用会一起高亮。若声明在节选之外，卡片会标明全文行号。「查看全文声明」临时展开完整程序，「回到引用」会恢复原节选。

在[逐层读取存储的例子](http://127.0.0.1:8787/decompiler?source=0x3480548054800101015f5260205ff3)里选中返回式中的 `x2`，按 F2。点「声明首行引用」里的 `x1`，再点 `x0`，就能看到两次读取的起点 `evm.callvalue()`。用左箭头按钮逐层回到原引用。每次最多显示六个单独出现的名字，展开资源时也会列出费用中的引用。这些链接描述词法引用，元组声明中的每个结果可能只用到其中一部分。

纯函数形参和不同分支里的同名变量分别处理。连续编号按整段标出。可变变量显示初始绑定，后续赋值可能改变它。范围循环和字节构造器另有绑定规则，遇到它们时保留普通词条。

例如 `overlay(hex"112233", 1, hex"ff")` 得到 `hex"11ff33"`。它返回新的字节串。写入点超过末尾时在空隙补零，写入空串时直接返回原值。`buffer = overlay(...)` 的赋值步骤才会替换当前绑定。词典按语言提交锁定，提交不匹配时停用提示，避免引用错误的语义。

### 操作提纲和纯函数

点「提纲」可以按行查看本段的调用与创建、存储写入、日志、退出和循环。
默认的「关键操作」把回滚与异常放在单独的筛选项里。点「全部」可查看所有已列出的操作。
每行可直接定位到当前视图里的那次出现，切换资源显示时会重新计算位置。
数字统计当前片段的静态出现次数，分支可能互斥，循环可能执行多次。
单个片段最多分析前 1,024 个操作或函数调用位置，达到上限时会显示提示。
下载的正式文件和 JSON 始终包括整个程序。

纯计算函数若只需要若干个字，声明可以从 `x0: uint256` 开始。
查看资源时，第一组费用随第一个实际参数显示。读入缓冲区的函数仍会传入 `buffer`。
网页逐一检查形参编号、实参数量、函数体和调用区间。

### ABI 布局和本地签名候选

展开「ABI」可在选择器和参数位置间跳转。选择器对应的分支会显示正文行数。点「开头」或「末尾」可以直接跳转，切换资源显示后会重新定位到对应视图。分支范围来自语法树，可能不包含多个入口共用的前置检查和返回代码。若多个选择器可以进入同一段代码，面板会标出「共用正文」。每个入口仍可分别定位到它自己的选择器比较。表格同时显示掩码、相对偏移、长度、步长和边界检查等依据。头部按 32 字节的字编号。只在某个分支里读取的头部会标明「分支内读取」。多字数组会跳过起始长度字，按步长给出固定的元素编号或动态下标 i，并列出元素内的字段偏移。未观察到的字段保持空缺。点参数、长度或字段旁的箭头会定位到对应的读取表达式。若变量已内联，阅读正文显示展开后的表达式，正式文件保留原来的 x 编号。推断的数组和元组字段是分析提示。正式文件中 `abi.head(i)`、`abi.element(data, i)` 和 `abi.field(base, i)` 的确切执行语义可悬停查看。

参数被转成 0 或 1，也可能只是为了做非零检测。若原值同时参与算术且没有通过布尔编码检查，仍显示 `unknown`。160 位掩码也兼容 `uint160`，字节串的布局也兼容 `string`。页面保留代码推断，只把本地字典中布局相符的名称列作额外建议。

符号扩展、低位掩码和左对齐的定长字节是三种不同的编码证据。`evm.signextend(2, x)` 使用低 24 位的符号位。若没有检查原值与规范编码相等，阅读器会注明「仅观察到用法」。例如 `uint256` 在输出时也可以被收窄。数组检查保留每次读取的独立身份。字节串中的「内容 +0」指长度字之后的首字节。

「原值用于」可以定位到直接消费参数的表达式。按用途推断需要同一参数的两处不同证据。例如[写入存储的值](http://127.0.0.1:8787/decompiler?source=0x5f3560e01c6312345678146011575f80fd5b60043580602435106020575f5ffd5b5f5500)还用于无符号比较，或同一个字既用于乘法也用于模乘，才会提示 `uint256`。[作为映射键的参数](http://127.0.0.1:8787/decompiler?source=0x5f3560e01c6312345678146011575f80fd5b600435805f52600360205260405f205490045f5260205ff3)若同时用于无符号除法或取模，也能得到该候选。这些用途无法验证源声明的位宽。

[有符号用法的例子](http://127.0.0.1:8787/decompiler?source=0x5f3560e01c6312345678146011575f80fd5b60043580601c575f5ffd5b5f135f5260205ff3)先排除零，再用有符号比较判断正负。界面标注 `int256` 和「位宽未校验」。若两处定位重复、运算证据缺失或读取不对应，界面撤下按用途推断的类型。

[范围检查的例子](http://127.0.0.1:8787/decompiler?source=0x5f3560e01c6312345678146011575f80fd5b60043560058110601f575f5ffd5b6020025f5260205ff3)先检查第一个头部字小于 5，再乘以 32。点击 ABI 中的「< 5」即可跳到检查点。动态参数的头部字可能表示偏移量。

签名字典是可选的。服务启动时读取 `EVM_SIGNATURES_FILE`，默认使用 `$XDG_DATA_HOME/lean-evm-decompiler-web/PublicFunctionSignature.facts`，未配置数据目录时使用 `~/.local/share`。空字符串禁用。可直接指向 [Gigahorse 的有序签名表](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/PublicFunctionSignature.facts)。在已有的 Gigahorse 源码目录中选择该文件即可，无需向任何第三方发送字节码。

```sh
EVM_SIGNATURES_FILE=/path/to/gigahorse-toolchain/PublicFunctionSignature.facts \
  .lake/build/bin/decompile-web 127.0.0.1 8787
```

词典每行是小写四字节十六进制选择器、制表符和规范函数签名，按选择器升序排列。展开面板时网页才会发起同源查询，每批至多 64 个选择器。服务二分查找并重新计算每条候选的 Keccak 前四字节。多条签名可能共用一个选择器。歧义、证据冲突或无法按字对齐时，页面不补全类型。字典结果不参与正式语言、产物复核或下载。

### 入口条件和选择器导航

试用 [两条分支都已证明的程序](http://127.0.0.1:8787/decompiler?source=0x60606040526004361061000e57005b5f5ffd)。短输入执行 `revert`，长输入执行 `stop`。分支证书行依次列出入口、短输入分支和长输入分支。点击条件与两个分支即可分别定位对应的源指令。展开资源能看到各个表达式的附加费用，原生 EVM 操作仍按其语义计费。

WETH9 已能生成完整的高级程序。若其他合约只有入口和选择器前缀通过检查，页面会显示已验证的长度判断、后继位置及可用的选择器表。点击比较位置或目标可查看原始 HIR、反汇编和字节。

## 地址分析视图

[地址查询](http://127.0.0.1:8787/?address=0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2&view=ssa) 提供高亮伪代码、源顺序及静态单赋值（SSA）三个标签页。它们分别对应 `--reading`、`--source-order`、`--ssa`，均未通过高级语言认证。从地址分析进入高级语言时会沿用所选入口 gas 策略。此后单独切换高级语言的策略不会更改上一次 HIR 查询。

标签页分别保存折叠状态，「复制代码」复制该视图的全文。行号旁箭头支持 Enter 和空格。阅读上下文允许选择入口 gas 小于 2^64 或不限制入口 gas。内存分析允许选择自适应或完整调用上下文。页面标明分析状态、已处理的上下文、可直接恢复的内存读取以及预算限制。视图缓存按原始字节码、阅读上下文和内存分析模式区分，命中时显示首次分析耗时。计时不含 RPC 取码和页面绘制。

## HTTP 接口

完整制品仍是一个带有精确 `Content-Length` 的 JSON 响应。大于 64 KiB 时，服务先提供 32 KiB，再按最多 1 MiB 分段写出，接收端按完整 UTF-8 解码。分段只改变发送方式，页面上的 `analysisMs` 仍衡量服务端生成制品所花的时间。

| 请求 | 结果 |
| --- | --- |
| `GET /api/decompile?address=0x…&context=evm64&detail=adaptive` | 规范区块、原始代码、三个阅读视图和分析状态。可选 `context=unrestricted`、`detail=contextual` |
| `POST /api/artifact` | 请求正文为带 `0x` 前缀的小写十六进制字符串，最多 49,152 个代码字节 |
| `GET /api/artifact?source=0x60015f5260205ff3` | 适用于短样例。较长的十六进制输入请使用 POST |
| `GET /api/artifact?address=0x…&blockHash=0x…` | 重新读取指定规范区块的运行时代码，生成同一接口的正式产物 |

三种产物请求都接受可选参数 `context=evm64` 或 `context=unrestricted`。后端在 `versions.profile` 和正式文件首行记录所选项。超过安全整数范围的 gas 上限使用十进制字符串。若入口有限，页面会标明可证明无法支付扩展费用的非空常量区间数，是否执行到该位置取决于实际输入。

产物接口返回 `analysisMs` 和 `artifact`。短样例也可直接从命令行请求。

```sh
curl -fsS -H 'Content-Type: text/plain' --data-binary '0x60015f5260205ff3' \
  http://127.0.0.1:8787/api/artifact
```

## 本地复核与测试

`lake test` 检查 RPC 固定区块、缓存隔离和阅读渲染。命令行工具来自同一固定依赖版本。构建该工具时给 C 编译器提供依赖库中的启动头文件路径。

```sh
lake build
lake test
core="$PWD/.lake/packages/lean_evm_decompiler"
CPATH="$core" lake build @lean_evm_decompiler/decompile
cli="$core/.lake/build/bin/decompile"
```

下载「返回 1」的完整正式文本和 JSON 后，分别保存为 `result.evm` 和 `result.json`，运行下列命令。复核自己的合约时请使用独立取得的原始字节码。

```sh
"$cli" verify-text result.evm --source 0x60015f5260205ff3
"$cli" verify result.json --source 0x60015f5260205ff3
```

[浏览器测试](Tests/browser/viewer.test.mjs) 使用本地模拟节点、实际 Lean 服务和 Chromium，覆盖 WETH9、Router02、正式文件的字节一致性、来源双向导航、错误回退和窄屏布局。运行前完成上述构建。已有 Chromium 时可跳过安装步骤，在测试命令前设置 `CHROMIUM_PATH`。

```sh
cd Tests/browser
npm ci
npx playwright-core install --only-shell chromium
npm test
```

在受 CPU 配额限制的环境中，例如浏览器、服务端与对照命令共用单核的 10%，
可用 `LEAN_EVM_BROWSER_WAIT_SCALE=20 npm test` 调整测试等待时限。
默认倍率为 1。倍率只用于测试运行器和浏览器操作的超时保护，
所有内容、定位、时长显示与交互断言保持原值。请把性能测量和限速回归分开报告。

## 导出单个离线 HTML 文件

下面的命令在核心仓库根目录运行。输入是十六进制运行时代码。打开生成的 HTML 不需要本地服务、签名字典或网络，复制单个文件就可以保留两种文本、定位信息、释义和原始字节码。文件会包含完整输入，分享前请检查内容。

```sh
lake build decompile
work="$(mktemp -d)"
exporter="/path/to/lean-evm-decompiler-web/offline/export_page.py"
python3 "$exporter" --file Tests/Fixtures/weth9.hex --out "$work/weth9.html"
printf '%s\n' "$work/weth9.html"
```

生成页面需要 Python 3.10 或更新版本和构建好的 `.lake/build/bin/decompile`。也可传入 `--cli` 指定本地程序。脚本会调用 `--artifact`，再用 `verify` 对照原始字节码，要求正式文件、阅读正文、HIR、布局和来源都通过。已有制品可用 `--packet saved.json` 代替重新导出，仍需提供 `--file`。语言版本必须匹配。已存在的输出文件、核验失败的制品和只有 HIR 的程序不会写入。若需不限制入口 gas，首次生成时传入 `--reading-context unrestricted`。

大型制品可以加 `--exact`，由配套 CLI 的 `verify-exact` 从原始字节码重新生成规范文件并逐字节核对。该模式只保留一份 Lean JSON 树。已重新排版或没有末尾换行的 JSON 请使用默认的 `verify`。严格模式默认使用 `evm64`。对于不限制入口 gas 的制品，显式传入 `--reading-context unrestricted`。两种核验都按制品状态区分完整正式程序和仅有 HIR 的结果。

1. 默认打开阅读版，右栏显示可关闭的中文旁注。旁注描述当前行的操作，如「从调用数据偏移 164 读头部字 5」。窄屏时放在代码下方。旁注不会写入代码或下载文件。
2. 选择入口，定位到分支或参数。「只看分支」也会限制速览和搜索范围。点击速览里的「存储写入」「外部调用」等项逐行定位。按住 Shift 点击可返回上一处。数字按出现的代码行计数，一个操作可能在多个分支重复。
3. 点击局部变量查看声明。点击操作名查看词条、独立例子和对应的 Lean 定义位置。点行号查看映射起点位于该行的指令，点其中一个 PC 后切换到正式文本即可查看对应位置。同一 PC 多次定位可依次查看不同位置。不同行可能共用指令，分支里的指令不一定执行。没有映射的行切换视图时，页面会提示是否用了估计位置。
4. 导出始终保存完整的正式文本，包含所有检查点。页面本身可以被修改，核验下载文件时请使用外部可信的原始运行时代码。

```sh
.lake/build/bin/decompile verify-text runtime.evm --source "$(cat Tests/Fixtures/weth9.hex)"
```

可选的 `--catalog /path/to/PublicFunctionSignature.facts` 使用本地签名表和 Python 的 PyCryptodome。脚本核对签名 Keccak 摘要的前四个字节。碰撞和字典缺项仍有可能。候选名称、参数提示、速览、变量定位和中文旁注均为阅读辅助，语义定理只覆盖成功生成的完整正式程序。

[导出脚本](offline/export_page.py) 使用同目录的 [HTML 模板](offline/single.html) 和阅读器的两个本地语言模块。将上例中的路径改为本仓库的位置。附加的[离线浏览器回归](Tests/browser/offline.test.mjs) 从本仓库根目录运行 `node --test Tests/browser/offline.test.mjs`。默认使用上面构建的核心依赖。也可用 `DECOMPILER_CORE` 指向同版本且已构建的独立核心源码目录。

## 部署

[用户级 systemd 单元](deploy/lean-evm-viewer.service) 默认仅监听本机。根据需要在 `~/.config/lean-evm-decompiler/viewer.env` 设置 `DECOMPILER_BIND`、`DECOMPILER_PORT` 或 `ETH_RPC_URL`。重新部署后执行 `systemctl --user restart lean-evm-viewer`。

```sh
install -Dm755 .lake/build/bin/decompile-web ~/.local/bin/decompile-web
install -Dm644 deploy/lean-evm-viewer.service ~/.config/systemd/user/lean-evm-viewer.service
systemctl --user daemon-reload
systemctl --user enable --now lean-evm-viewer
```
