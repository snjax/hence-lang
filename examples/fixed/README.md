# Контракт с инвариантом на Lean

Профиль `fixed` собирает конструктор, чтения, изменения состояния и события из одного файла. [Settings.lean](Settings.lean) хранит две границы и адрес управляющего. [Buckets.lean](Buckets.lean) распределяет фиксированную сумму между тремя полями. В исходниках нет тактик или доказательств.

```sh
python3 scripts/fem.py explain examples/fixed/Settings.lean --engine fixed
python3 scripts/fem.py build examples/fixed/Settings.lean .work/Settings --engine fixed --trust native
python3 scripts/fem.py verify examples/fixed/Settings.lean .work/Settings --engine fixed --trust native
```

Используй доверенный локальный файл Lean. Его команды выполняются при разборе, в том числе в `explain` и `verify`. Каталог для `build` должен быть пустым или отсутствовать. Файлы полученного пакета при `verify` служат только данными. Проверяющий заново генерирует утверждение и доказательство из локального исходника, сравнивает файлы и повторяет проверку в Lean.

## Балансы по адресам

В [Shares.lean](Shares.lean) поле `balance : Nat[address]` по умолчанию равно нулю для каждого адреса. Условие `invariant sumsTo s.balance s.total` охватывает все балансы. Автору не нужно хранить список участников. Значение `msg.sender` берётся из текущего кадра вызова. ABI метода `send(address,uint256)` содержит только получателя и сумму.

```lean
external send(dst : address, n : uint256) =>
  update s { balance[msg.sender] -= n, balance[dst] += n }
```

Обе дельты образуют один перевод независимо от порядка записи. При совпадении адресов проверяется достаточность средств, затем баланс сохраняется. Суммы должны совпадать синтаксически. Для сложного одинакового выражения можно ввести имя через `let`. При нехватке средств вызов откатывается.

```sh
python3 scripts/fem.py build examples/fixed/Shares.lean .work/Shares --engine accounts
python3 scripts/fem.py verify examples/fixed/Shares.lean .work/Shares --engine accounts
```

Профиль `accounts` поддерживает ровно одно поле `Nat` и одно `Nat[address]`. Их имена и порядок произвольны. Общая сумма занимает слот 1, баланс — слот `2 + адрес`. Проверка охватывает нулевую инициализацию, ABI и сохранение суммы в любой конечной истории прямых вызовов после успешного развёртывания вне адресов предкомпилятов, включая откаты и любой запас газа. Обязательство по сохранению суммы действует даже при пропуске инварианта. Дополнительный инвариант компилятор обязан вывести из этого свойства, иначе сборка завершится ошибкой.

В `Expected.lean` видны исходное описание, конкретные байты и условия проверки, в `Certificate.lean` — доказательство, в `Request.lean` — итоговая теорема `delivered` с инвариантом исходного контракта. Внешние вызовы и ограничения на выпуск пока не поддерживаются. В примере любой адрес может вызвать `joinPool` и выпустить себе доли.

Чтобы опубликовать событие, добавь его объявление перед методами и допиши `emit` к обновлению.

```lean
event Transfer(indexed address, indexed address, uint256)
external send(dst : address, n : uint256) =>
  update s { balance[msg.sender] -= n, balance[dst] += n }
    emit Transfer(msg.sender, dst, n)
```

В одном обновлении допустимо одно событие. Аргументы можно брать из входов метода, `msg.sender`, `msg.time` и констант. Компилятор добавляет событие в ABI. При проверке байткода Lean сопоставляет весь журнал с описанием, включая адрес контракта, сигнатуру, индексированные поля и данные. Успешный перевод себе создаёт запись, откат сохраняет прежний журнал.

## Расход газа на выбор метода

Профили `fixed` и `accounts` поддерживают оптимизацию по ожидаемой нагрузке. Если известно ожидаемое число вызовов контракта за весь срок работы, передай `--expected-calls N` в `build` или `certify`.

```sh
python3 scripts/fem.py build examples/fixed/Buckets.lean .work/Buckets100 --engine fixed --expected-calls 100
python3 scripts/fem.py verify examples/fixed/Buckets.lean .work/Buckets100 --engine fixed
```

Для 1–3 методов компилятор выбирает порядок линейных сравнений. Для 4–22 методов он также сравнивает обычный диспетчер и дополнительные индексные таблицы, где на корзину приходится не более двух селекторов. Выбирается минимум суммы газа на развёртывание и на выбор метода в `N` корректных вызовах по тарифам Cancun. По умолчанию методы равновероятны. Если передать частоты через `--call-weight`, частые селекторы проверяются первыми в линейном списке и внутри каждой корзины. При равенстве предпочтение получает меньший средний расход на вызов. Распределение отказов, возврат газа за изменения хранилища и эффекты разного остатка газа у получателей в расчёт не входят. На реальной нагрузке отдельный метод может подорожать.

`--expected-calls 0` минимизирует расход на развёртывание. Без флага действует прежний выбор с приоритетом быстрых вызовов. Вне диапазона 1–22 компилятор сообщает, что пропустил настройку. Для `verify` и `prove --package` повторять настройку не нужно. Проверяющий заново собирает варианты из исходника, если байты отличаются от обычного варианта, и проверяет выбранный пакет в Lean.

## Что задаёт автор

В [Count.lean](Count.lean) состояние, интерфейс и переходы умещаются в одно объявление.

```lean
import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : Nat
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
}
```

Файл называется так же, как контракт. Два имени в скобках обозначают состояние на входе и контекст текущего вызова. Они не входят в ABI. Параметры метода и конструктора не могут скрыть эти имена. Все пропущенные в конструкторе поля равны нулю. При отсутствии конструктора нулю равны все поля. Для обновления правило другое. Пропущенное поле сохраняет значение.

В [Buckets.lean](Buckets.lean) есть конструктор, инвариант и индексированное событие. Каждая строка `invariant` добавляет ещё одно обязательное условие. У `event Updated(indexed address, uint256)` сигнатура `Updated(address,uint256)`, первый аргумент попадает в тему журнала. Для чтения поля достаточно `view available() : uint256 => s.left`.

[Макрос](../../FormalEVM/DSL/Fixed/Contract.lean) раскрывается в те же определения `State`, `init`, `methods`, `events` и `invariant`, которые можно написать явно. В развёрнутой записи [Settings](Settings.lean) поле с нулевым значением по умолчанию объявляется как `low : Nat := 0`. Lean отклонит пропуск поля без значения по умолчанию. Порядок полей определяет номера слотов. Вне записи все слоты после создания должны быть нулевыми.

В [Settings](Settings.lean) конструктор устанавливает `low = 0`, а верхнюю границу получает из аргумента. Автопрувер обязан установить инвариант после создания и после каждого успешного перехода. Удаление условия `n ≤ s.high` в `setFloor` ломает доказательство. Сам инвариант не добавляет инструкций в EVM. Условие `require` входит в исполняемую логику. Без объявления `invariant` остаются проверки представимости состояния и ABI.

```lean
external configure(who : address, n : uint256) => do
  require (msg.sender = s.manager ∧ s.low ≤ n)
  update s { manager = who, high = n } emit changed(who,n)
```

В ABI попадают `who` и `n`. Контекст `msg` в `creation` относится к созданию контракта, в `api` к текущему вызову. Значение `s` одно и то же для всех выражений перехода, включая аргументы события. Пропущенные поля сохраняются. При `update s { left = s.right, right = s.left }` значения меняются местами независимо от порядка записи. Два назначения одного поля в одном блоке дают ошибку компиляции.

```lean
external move(n : uint256) => do
  require (msg.sender = s.manager)
  update s { left -= n, right += n }
```

При нехватке средств или переполнении слова весь переход отклоняется. Чтобы использовать вычисленный результат несколько раз, назови его через `let`, как в `Buckets.move`. Список `events` задаёт допустимые события с типами и флагами `indexed`.

## Внешнее чтение

[OracleCache](OracleCache.lean) показывает баланс этого контракта в ERC‑20 и по запросу сохраняет снимок.

```lean
view live() : uint256 => readWord s.token "balanceOf" [msg.self]
external sync() => do
  let amount ← readWord s.token "balanceOf" [msg.self]
  update s { cached = amount }
```

```sh
python3 scripts/fem.py build examples/fixed/OracleCache.lean .work/OracleCache --engine fixed
python3 scripts/fem.py prove examples/fixed/OracleCache.lean --engine fixed --constant token --package .work/OracleCache
python3 scripts/test_oracle_cache.py .work/OracleCache
```

Компилятор выводит сигнатуру `balanceOf(address)` из запроса. Вызов выполняется через `STATICCALL`. Принимается ровно одно слово в 32 байта. Любое его значение допустимо. Ошибка вызова или другая длина ответа приводят к откату. Пока идёт `sync()`, блокировка запрещает вложенный вход во все методы, включая `stored()`. Во время `live()` вложенное чтение разрешено. Значение снимка может устареть сразу после завершения вызова.

Поддержан один прямой запрос к адресу из поля состояния. В запрос можно передать `msg.self`, `msg.sender` и параметры типа `address` из ABI клиента в любом порядке, в том числе повторно. У клиента может быть до семи параметров типа `address` в этом профиле. Результат можно вернуть или записать в одно поле. Инвариант должен гарантировать, что адрес помещается в 160 бит.

[AllowanceCache](AllowanceCache.lean) передаёт два адреса в `allowance(address,address)`. Владелец — отправитель текущего вызова, получатель разрешения — сам контракт. Поле `cached` содержит последний общий снимок. Снимок нельзя использовать как подтверждение разрешения другого отправителя.

[AllowanceQuery](AllowanceQuery.lean) позволяет читать разрешение произвольной пары адресов. Метод `live(owner, spender)` передаёт оба адреса токену, а `sync(owner)` использует самого клиента как `spender`. Автопрувер проверяет ширину всех входных адресов до обращения к токену, в том числе когда тело метода использует только часть аргументов.

В пакете `assumptions.json` содержит номера слотов, селекторы, источники аргументов и условия проверки. [Timed.TotalWithPeers](../../FormalEVM/IR/Auto/ExternalLifetime.lean) требует `Coverage.SupportedSeries` для установленных после создания байтов. Оно означает, что модель EVM может выполнить дочерние вызовы, включая откаты. Достоверность ответа ERC‑20 остаётся за рамками профиля `abi-only`. Аналогичное условие входит в доказательство свойства и продолжения после миграции с внешними вызовами.

## Вызовы с изменением состояния токена

В [Collection](Collection.lean) метод `collect` вызывает `transferFrom` и запоминает запрошенную сумму. [Treasury](Treasury.lean) дополнительно проверяет адрес управляющего при каждом выводе.

```lean
external pay(dst : address, n : uint256) => do
  require (msg.sender = s.manager)
  transfer s.token dst n
  unchanged s
```

`unchanged s` оставляет локальные поля без изменений. Вызов токена сохраняется. `msg.sender` относится к текущему кадру вызова. При создании `Treasury` поле `manager` получает адрес создателя контракта.

Метод может выполнить последовательность вызовов `transfer` и `transferFrom` через `CALL` с нулевым ETH и затем присвоить нескольким локальным полям значения входных аргументов. Все присваивания описывают одно итоговое состояние. Адрес токена берётся из хранилища. Пока идёт операция, повторный вход в любой метод клиента, включая чтение, отклоняется. Байткод принимает только успешное завершение с 32 байтами результата, равными слову `1`. Отсутствующий ответ, `false`, другая длина, другое значение или отказ токена откатывают операцию вместе с эффектами дочернего вызова.

В [BatchPay](BatchPay.lean) два перевода выполняются в порядке записи. Обе операции расходуют одно разрешение. Если вторая операция не проходит, первая тоже откатывается, включая изменения балансов, разрешений и журнал событий. В `assumptions.json` поле `following` содержит все запросы после первого в исходном порядке. Весь метод защищён одной блокировкой.

```lean
external split(first : address, second : address, a : uint256, b : uint256) => do
  transferFrom s.token msg.sender first a
  transferFrom s.token msg.sender second b
  update s { last = b }
```

При проверке только по ABI токен может вернуть `true` и ничего не перевести. Успех `collect` доказывает получение ожидаемого ответа. Для вывода о зачисленной сумме требуется спецификация поведения токена. `fem.py link` пока поддерживает чтение полей внешнего контракта и отклоняет клиентов с такими изменяющими вызовами.

```sh
python3 scripts/fem.py build examples/fixed/Collection.lean .work/Collection --engine fixed
python3 scripts/test_fixed_collection.py .work/Collection
python3 scripts/fem.py build examples/fixed/Treasury.lean .work/Treasury --engine fixed
python3 scripts/test_fixed_treasury.py .work/Treasury
python3 scripts/fem.py build examples/fixed/BatchPay.lean .work/BatchPay --engine fixed --trust native
python3 scripts/test_fixed_batchpay.py .work/BatchPay
```

## Общий интерфейс для чтения и записи

В [Collection](Collection.lean) один интерфейс задаёт ABI для обоих направлений. `readFrom` использует `STATICCALL`, а `requireTrue` использует `CALL`. При перепутанном виде метода или количестве аргументов Lean отклоняет описание.

```lean
interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

-- Внутри контракта
view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
external deposit(amount : uint256) => do
  requireTrue s.token Asset.transferFrom(msg.sender, msg.self, amount)
  update s { total += amount }
```

[Deposits](Deposits.lean) накапливает подтверждённые суммы. После последнего подтверждения допускаются `+=` и `-=` с проверкой диапазона. Если результат отрицателен или не помещается в слово, откатывается вся операция, включая эффекты уже выполненных переводов. При одной лишь привязке ABI счётчик описывает запрошенные суммы. Для вывода о реальных балансах требуется дополнительное свойство токена. У примера нет метода вывода, используйте его только для тестов.

```sh
FIXED_ANVIL=1 python3 -B scripts/test_fixed_deposits.py
```

## Расчёт до внешнего вызова

Поля можно группировать по типу в порядке размещения в хранилище. Запись `state coinX, coinY : address` добавляет для каждого адреса инвариант `< 2^160`. В модели оба поля имеют тип `Nat`. Проверяются и конструктор, и каждый переход. Поля без начального значения равны нулю.

[Product](Product.lean) задаёт два направления обмена через один интерфейс токена. В методе `sellX` автор указывает формулу, границы допустимого результата и итоговые изменения резервов.

```lean
external sellX(dx : uint256, minY : uint256) => do
  let nextX ← checked (s.x + dx)
  let dy ← checkedMax (dy * nextX ≤ dx * s.y)
  require (0 < dy ∧ minY ≤ dy)
  requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, dx)
  requireTrue s.coinY Asset.transfer(msg.sender, dy)
  update s { x = nextX, y -= dy }
```

Здесь `checkedMax` выбирает наибольший целый результат, удовлетворяющий указанной границе. Допустимы формы `q * d ≤ n` и `d * q ≤ n`. При нулевом знаменателе максимума нет, вызов откатывается. Выражения `n` и `d` вычисляются с проверками, а само произведение `q * d` в байткоде не нужно. [Общая теорема](../../FormalEVM/DSL/Fixed/CheckedMax.lean) устанавливает, что при успехе каждое большее значение нарушает ограничение.

Для округления вверх предусмотрена обратная форма `let q ← checkedMin (n ≤ q * d)`. Она работает и при `n = 2^256 − 1` и `d = 2`. Код не вычисляет `n + d − 1`, которое в этом случае переполнилось бы. Сейчас эта форма раскрывается в семь проверяемых арифметических операций.

Вычисления идут над `Nat`. Оператор `checked` раскрывается в проверки каждой операции `+`, `-`, `*` или `/`. Отрицательная разность, промежуточный результат больше `2^256 - 1` и деление на ноль приводят к отказу. Деление округляется вниз. В примере умножение должно поместиться в слово до деления. Результат такого расчёта можно передать на место `uint256`, использовать в последующих проверках, изменениях состояния и событии. Поле `before` в `assumptions.json` хранит план расчёта и проверок до первого вызова.

Файл [Product.rules](Product.rules) задаёт пять свойств поверх модели. Первой командой можно проверить все пять до выбора представления в EVM. Вторая команда использует тот же файл для проверки байткода с конкретным ERC‑20. Если в правиле `sends` перепутать `coinX` и `coinY`, выдача сертификата прервётся.

```sh
python3 scripts/fem.py prove examples/fixed/Product.lean --engine fixed --trust z3 --rules examples/fixed/Product.rules --out .work/ProductModel.lean
python3 scripts/fem.py certify examples/fixed/Product.lean .work/ProductChecks --engine fixed --trust z3 --link-token --rules examples/fixed/Product.rules
```

Чтобы проверить отдельное свойство или привязать его к уже собранному пакету, можно задать выражение прямо в командной строке.

```sh
python3 scripts/fem.py explain examples/fixed/Product.lean --engine fixed
python3 scripts/fem.py build examples/fixed/Product.lean .work/Product --engine fixed --trust z3
python3 scripts/fem.py prove examples/fixed/Product.lean --engine fixed --package .work/Product \
  --trust z3 --nondecreasing 'x * y' --out .work/ProductBound.lean
python3 scripts/fem.py prove examples/fixed/Product.lean --engine fixed --package .work/Product \
  --trust z3 --post sellX 'x*y <= result.x*result.y && result.x*result.y < x*y + result.x' \
  --out .work/ProductRounding.lean
python3 scripts/fem.py link-token examples/fixed/Product.lean .work/Product \
  --trust z3 --out .work/ProductTokens.lean
FIXED_ANVIL=1 python3 -B scripts/test_fixed_product.py --linked
```

Проверка `prove` устанавливает неубывание произведения двух полей состояния. Для пакета это свойство переносится на каждый шаг поддерживаемых историй прямых вызовов после успешного создания. Проверка `link-token` отдельно связывает запросы с поведением двух экземпляров конкретного ERC‑20 при выполнении условий о коде и состоянии токенов. Равенство резервов фактическим балансам при произвольных переводах извне из этих двух утверждений не следует.

Условие `--post sellX` проверяется для каждого успешного обмена. Здесь `x` и `y` обозначают резервы на входе, `result.x` и `result.y` обозначают их значения после вызова. Нижняя граница не позволяет выплатить лишнее. Строгая верхняя граница ограничивает недоплату величиной меньше одной минимальной единицы выходного токена при положительном `result.x`. Это локальная оценка. Она ничего не утверждает о накопленной ошибке за серию обменов.

Это тест компилятора. Метод `supply` зачисляет средства без выпуска долей и без права вывода. Не предусмотрены комиссия, проверка отличия адресов токенов или защита от произвольного пополнения. Используйте только в локальном стенде.

## Другие методы с подтверждением

В [Settlement](Settlement.lean) интерфейс сервиса задаёт типы один раз. Для его объявления откройте `FormalEVM.DSL.Fixed.Peer`.

```lean
interface Clearing {
  external settle(address, uint256) : bool
}

-- Внутри contract Settlement
external record(n : uint256) => do
  requireTrue s.service Clearing.settle(msg.sender, n)
  update s { last = n }
```

`requireTrue` требует успешного `CALL` с единственным словом `true`. Аргументами могут быть `msg.sender`, `msg.self` и входные параметры соответствующего типа (`address` или `uint256`), а для `uint256` также результаты `checked`. Компилятор сверяет типы до кодирования, даже если в модели оба числа имеют тип `Nat`. Адрес сервиса берётся из состояния. На время вызова действует та же блокировка, что при переводах.

```sh
python3 scripts/fem.py explain examples/fixed/Settlement.lean --engine fixed
python3 scripts/fem.py build examples/fixed/Settlement.lean .work/Settlement --engine fixed --trust native
```

В `assumptions.json` для каждого `CALL` указаны полная сигнатура, селектор, поле с адресом и источники значений. Для `Settlement` проверяется, что запись происходит только после подтверждения. О том, что именно сделал сервис, из его ответа ничего не следует.

## Связь с проверенным ERC‑20

Для `Collection`, `Deposits`, `Treasury`, `Product` и `BatchPay` можно проверить запросы к конкретному [токену](../../FormalEVM/IR/Auto/Batch/TokenPeer.lean). Команда берёт код создания и исполнения из `backend/token.creation.hex` и `backend/token.runtime.hex`. Чтобы проверить свои копии этих байтов, укажите `--creation` и `--runtime`. Сертификат относится только к этой реализации ERC‑20.

```sh
python3 scripts/fem.py build examples/fixed/Collection.lean .work/Client --engine fixed --trust native
python3 scripts/fem.py link-token examples/fixed/Collection.lean .work/Client --trust native --out .work/LinkedToken.lean
```

`link-token` заново проверяет пакет клиента и выводит из DSL адреса назначения, имена методов, типы аргументов и результатов, режим чтения или записи. Lean связывает переданные аргументы с декодированными значениями у токена. Для успешного изменяющего вызова при указанных ниже условиях доказан переход по спецификации токена с событиями. Решение об успешности конкретного вызова зависит в том числе от газа, баланса и разрешения на перевод.

Адрес, заданный при создании клиента, должен содержать именно этот код и не быть прекомпилятом. Для интерпретации состояния при каждом вызове нужны достижимое состояние токена, соответствие хранилища этому состоянию и разделение используемых ключей. Внешнюю сеть команда не опрашивает. Для режима `native` дополнительные зависимости перечислены в `.lean.trust.json`.

Собрать и проверить весь контракт с платежами можно одной командой.

```sh
python3 scripts/fem.py certify examples/fixed/BatchPay.lean .work/BatchPay \
  --engine fixed --link-token --trust native
```

Для [BatchPay](BatchPay.lean) автопрувер выводит оба вызова `transferFrom` из тела `split`. [Теорема о переводах](../../FormalEVM/IR/Auto/Batch/TokenCoverage.lean) связывает их с двумя последовательными исполнениями одного ERC‑20. Для каждого затронутого счёта на успешном пути выполнено `итог + списания = начало + зачисления`, даже если получатели совпадают. Адреса токенов и нужные ключи балансов и разрешений выводятся из DSL. Достаточно соответствия состояния токенов на входе (`Calls.Ready`) и разделения слотов разных ячеек (`Calls.Separated`). Методы без изменяющих запросов рассматриваются отдельно. Совмещать в одном методе платежи и внешние чтения этот профиль пока не позволяет.

Для метода без исходящих платежей (`NoSends`) автопрувер [связывает ответы токена](../../FormalEVM/IR/Auto/Batch/TokenValues.lean) с его состоянием на входе. Это распространяется и на метод, который записывает прочитанный `allowance` в собственное хранилище. Требуется соответствие исходных данных для прочитанных ключей (`Calls.Ready`). Сертификат связывает каждое полученное слово с моделью токена, а итоговый ответ клиента с исполнением его DSL на этих значениях. Проверка `python3 -B scripts/test_fixed_token_reads.py` также воспроизводит на Anvil чтения `totalSupply`, `balanceOf` и `allowance`.

## Свойство при явном допущении

Допустим, во всех успешных ответах `count()` значение не превосходит 100. Тогда для [CountCache](CountCache.lean) можно проверить, что после создания и после каждого вызова `saved ≤ 100`. Сам [Count](Count.lean) такого ограничения не гарантирует. Команда проверяет следствие из гипотезы, которую нужно отдельно обосновать для конкретного окружения.

```sh
python3 scripts/fem.py prove examples/fixed/CountCache.lean --engine fixed \
  --bound 'saved <= 100' --assume 'count() <= 100' --out .work/Bound.lean
```

Без `--package` проверяются конструктор и все методы DSL. Для проверки байткода добавьте `--package .work/CountCache --trust native` к команде и выберите новый путь `--out`. Пакет должен быть собран с той же политикой доверия. `--assume` можно повторить для разных сигнатур. Каждое допущение применяется ко всем адресам и аргументам указанного геттера. Закон ограничивает только успешный ответ длиной 32 байта. При неуспехе или другой длине ответа остаётся обычное поведение клиента. Допущения и хеш доказательства сохраняются в файле `.lean.assumptions.json`.

[AssumedProperty](../../FormalEVM/IR/Auto/Batch/Assumed.lean) включает обычное доказательство исполнения при `SupportedSeries` без ограничений на значение ответа. Для дополнительного вывода о `saved` проверяются фактические записи `STATICCALL` от клиента, адрес, полные данные запроса и полученное слово. При совпадении селекторов условие должно выполняться для всех соответствующих интерпретаций. Ограничение не добавляет проверки в исполняемый код.

## Проверенный внешний геттер

[CountCache](CountCache.lean) сохраняет значение `count()` из [Count](Count.lean). Для проверки нужны оба исходника и оба пакета.

```sh
python3 scripts/fem.py build examples/fixed/CountCache.lean .work/CountCache --engine fixed --trust native
python3 scripts/fem.py build examples/fixed/Count.lean .work/CountFixed --engine fixed --trust native
python3 scripts/fem.py link examples/fixed/CountCache.lean .work/CountCache \
  examples/fixed/Count.lean .work/CountFixed --trust native --out .work/FixedLink.lean
lake env lean --trust=0 .work/FixedLink.lean
```

Команда заново проверяет сборку по доверенным исходникам и связывает запросы с геттерами по полному ABI. Например, `count() returns (address)` имеет тот же селектор, что и `count() returns (uint256)`, но Lean отклонит такую пару. В этом примере дополнительные аксиомы `native_decide` перечислены в `.work/FixedLink.lean.trust.json`. Для проверки без них убери `--trust native` во всех трёх командах и используй новые каталоги.

[Timed.TotalWithCatalog](../../FormalEVM/IR/Auto/Batch/Catalog.lean) требует, чтобы после создания клиента по выбранным адресам стоял проверенный runtime поставщика и адреса не были прекомпилами. В этом случае у дочернего вызова есть исход при любом бюджете газа, включая откат и исключение. При соответствии хранилища состоянию поставщика [GetterValues.success](../../FormalEVM/IR/Auto/Batch/GetterValues.lean) дополнительно связывает аргументы и байты успешного ответа с DSL. Соответствие публичных полей проверено по раскладке слотов. Значение действительно на момент чтения. Совместная история произвольных изменений обоих контрактов остаётся за пределами этого сертификата.

Сейчас `link` принимает одного поставщика с локальными методами и геттерами полей. Все прямые запросы клиента должны покрываться этим поставщиком.

## Свойство для всех вызовов

В [Buckets](Buckets.lean) одна операция может перебросить часть средств в резерв. Проверим, что сумма трёх полей сохраняется. Первая команда использует только спецификацию. Следующие команды собирают контракт и проверяют то же свойство с привязкой к байтам.

```sh
python3 scripts/fem.py prove examples/fixed/Buckets.lean --engine fixed \
  --constant 'left + right + reserve' --out .work/Sum.lean
python3 scripts/fem.py build examples/fixed/Buckets.lean .work/Buckets --engine fixed --trust native
python3 scripts/fem.py prove examples/fixed/Buckets.lean --engine fixed \
  --constant 'left + right + reserve' --package .work/Buckets --trust native --out .work/Calls.lean
```

`--constant`, `--nondecreasing` и `--nonincreasing` сравнивают значение выражения до и после **каждого** вызова. Выражения состоят из полей `Nat`, натуральных констант, `+`, `*` и скобок. Утверждение `--constant 'left + right'` для этого контракта ложно. Его проверка завершится ошибкой.

Без пакета [Claim](../../FormalEVM/DSL/Fixed/Property.lean) доказывает свойство для всех переходов из состояний, удовлетворяющих инварианту. С пакетом `--out` дополнительно включает [ExactProperty](../../FormalEVM/IR/Auto/Batch/Property.lean) для всех конечных историй прямых вызовов после успешного создания. Для каждого шага учитываются откаты и соответствие слотов состоянию DSL. В `.lean.trust.json` при расширении доверенной базы можно увидеть, какие факты потребовались для свойства и для самого пакета.

## Нелинейный инвариант

[Bounds.lean](Bounds.lean) задаёт `s.low * s.low ≤ s.high * s.high`. Для конструктора требуется вывести `1 ≤ ceiling²` из ненулевой верхней границы. Для `set` нужно вывести `lo² ≤ hi²` из `lo ≤ hi`. Обе задачи возникают при проверке спецификации и не требуют возведения в квадрат в байткоде.

```sh
python3 -m venv .work/solvers
.work/solvers/bin/python -m pip install -r requirements-solvers.txt
for solver in z3 cvc5
do
  .work/solvers/bin/python scripts/fem.py build examples/fixed/Bounds.lean .work/Bounds-$solver --engine fixed --trust "$solver"
  .work/solvers/bin/python scripts/fem.py verify examples/fixed/Bounds.lean .work/Bounds-$solver --engine fixed --trust "$solver"
done
cmp .work/Bounds-z3/creation.hex .work/Bounds-cvc5/creation.hex
```

Линейные цели сначала обрабатывает `omega`. Параметр `--trust z3` или `--trust cvc5` разрешает Lean принять отдельное утверждение при ответе `unsat` на предпосылки с отрицанием цели. В доверенную базу входят переводчик задачи, программа запуска, выбранный солвер и нативные вычисления Lean. В `trust.json` записаны фактические зависимости итоговой теоремы, включая текст и SHA-256 каждого запроса. Вариант `--trust native` разрешает только дополнительные нативные вычисления. Без флага доступны стандартные аксиомы Lean.

## Что проверять в пакете

* `abi.json`, `creation.hex` и `runtime.hex` содержат интерфейс и программы. Аргументы конструктора нужно кодировать отдельно.
* `Expected.lean` фиксирует исходник, байты и условие `Delivery`. `Certificate.lean` содержит сгенерированное доказательство. `Request.lean` связывает его с условием в теореме `FormalEVM.Request.delivered`.
* [Timed.Total](../../FormalEVM/IR/Auto/Batch/Total.lean) для локальных контрактов охватывает любую конечную последовательность прямых вызовов после успешного создания вне адресов предкомпилятов в модели проекта. Включены отказы, состояние и связь с историей DSL. Область этого генератора ограничена локальными действиями, плоской записью `Nat`, поддержанными операциями и статическим ABI. Вызовы внешних контрактов находятся за пределами этого профиля.

## Обновление без перемещения данных

[CountV2](CountV2.lean) добавляет к счётчику поле `checkpoint` и инвариант `checkpoint ≤ total`. Подготовь оба пакета и проверь переход.

```sh
python3 scripts/fem.py build examples/fixed/Count.lean .work/Count --engine fixed --trust native
python3 scripts/fem.py build examples/fixed/CountV2.lean .work/CountV2 --engine fixed --trust native
python3 scripts/fem.py upgrade examples/fixed/Count.lean .work/Count \
  examples/fixed/CountV2.lean .work/CountV2 --engine fixed --trust native --out .work/Switch.lean
```

`upgrade` повторно проверяет оба пакета и строит одну теорему о конкретных байтах. Имена и порядок существующих полей должны сохраниться. Неиспользованные слоты старого контракта равны нулю, поэтому новое поле тоже получит ноль. Конструктор второй версии при замене кода не запускается. Инвариант `checkpoint = total` подошёл бы для начального состояния, но при обновлении уже накопленного счётчика равенство может нарушиться.

[Timed.Extension и Timed.Continue](../../FormalEVM/IR/Auto/Batch/Migration.lean) доказывают совместимость для любого допустимого прежнего состояния и проверяют дальнейшие прямые вызовы после замены кода. Предполагается, что замена сохраняет хранилище. Реализация прокси, права на обновление, перенос значений между слотами и сохранение поведения старых методов требуют отдельных спецификаций. Исходники должны быть доверенными локальными файлами Lean с обычными однострочными `import`. При совместной проверке каждая версия получает своё пространство имён.

Запусти `python3 scripts/test_fixed_upgrade.py --trust z3` или выбери `cvc5` для проверки перехода с линейной границы на квадратную и отрицательного примера со счётчиком. При `--out` рядом с доказательством появится отчёт `.lean.trust.json` с разделением зависимостей между `Earlier`, `Later` и `FixedUpgrade` при использовании дополнительных доверенных компонентов.
