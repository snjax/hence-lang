# Язык контрактов Hence

Для текстовой спецификации с вычисляемым результатом начните с [примера Auto](amm.md). Для вызовов других контрактов используйте **Fixed**. В одном файле Lean можно задать состояние, инварианты, ABI, события и отказы. В примерах ниже разработчик не пишет доказательств. Компилятор предлагает байткод, а проверяющий строит в Lean утверждение о конкретных байтах и проверяет его.

В [условиях соответствия байткода](conformance.md) указано, как для каждого профиля проверяются хвост calldata, сохранность состояния и повторный вход.

| Задача | Исходник | Профиль |
| --- | --- | --- |
| Счётчики, лимиты, балансы, разрешения, вызовы по интерфейсу | [Fixed на Lean](../examples/fixed/README.md) | `fixed` |
| Завершённый переход перед вызовом, закрытый граф адресатов | [Публикация и повторный вход](reentrancy.md) | `cei` |
| Локальные переходы со скалярами и сущностями в текстовом DSL | [Auto](../examples/auto/README.md) | `auto` |
| Обмен ETH и токенов, маршруты через второй пул | [Exchange на DSL.Service](../examples/historical/Exchange.md) | `market` или `market-slices` |

У профилей разные грамматики и границы автоматической проверки. Расширение `.hence` встречается и у Auto, и у специализированных протоколов. Полный список профилей и условий есть в [справочнике CLI](../scripts/hence.md).

## Первый контракт Fixed

[Count.lean](../examples/fixed/Count.lean) хранит одно число. Любой адрес может увеличить его и прочитать результат.

```lean
import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : Nat
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
}
```

Запускайте команды из корня репозитория. Для `build` выберите пустой или ещё не существующий каталог. **Используйте только доверенные исходники Lean**. При загрузке `.lean` могут выполняться команды, в том числе в `explain` и `verify`.

```sh
python3 scripts/hence.py explain examples/fixed/Count.lean --engine fixed
python3 scripts/hence.py build examples/fixed/Count.lean .work/Count --engine fixed --trust native
python3 scripts/hence.py verify examples/fixed/Count.lean .work/Count --engine fixed --trust native
```

`explain` показывает распознанные методы, в этом примере `count()` и `increase(uint256)`. `build` создаёт пакет. `verify` заново получает проверяемое утверждение из локального исходника, сверяет файлы пакета и повторяет проверку. При `--trust native` в доверенную базу входят нативные вычисления Lean.

- `state` объявляет хранимое поле. У `total` начальное значение 0. Внешний доступ к чтению задаёт `view`.
- `external` задаёт метод с возможностью изменения состояния. Имена и типы параметров пишутся один раз. В `increase` нет возвращаемого значения.
- `s` обозначает состояние на входе. Второй параметр контракта даёт контекст текущего вызова. В счётчике он не используется, поэтому назван `_msg`.
- `uint256` описывает слово ABI. В модели `Nat` хранит целые неотрицательные числа. Если результат увеличения не помещается в слово хранилища, вызов откатывается. Переполнения с переходом через ноль нет.

## Переход и инвариант

В [SpendingLimit.lean](../examples/fixed/SpendingLimit.lean) конструктор задаёт доступную и общую суммы. Для `spent` действует начальный ноль.

```lean
import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract SpendingLimit (s, msg) {
  state available, spent, total : Nat
  invariant s.available + s.spent = s.total
  error Insufficient(address, uint256, uint256)
  error AboveLimit(uint256)
  error Zero()

  constructor(amount : uint256) => return {available := amount, total := amount}

  view remaining() : uint256 => s.available
  external spend(n : uint256) => do
    require (0 < n) else Zero()
    require (n ≤ s.available) else Insufficient(msg.sender, s.available, n)
    require (n ≤ 10) else AboveLimit(n)
    update s { available -= n, spent = ? }
}
```

`update` описывает одно согласованное изменение. Справа доступны значения на входе, поэтому `update s { left = s.right, right = s.left }` меняет два значения местами. Пропущенные поля сохраняются. Для промежуточных величин можно использовать `let`, как в [Buckets.lean](../examples/fixed/Buckets.lean).

Здесь `available -= n` задаёт точную разницу. `spent = ?` просит вывести значение из инварианта. Для остатка 12, прежнего расхода 3 и вызова `spend(5)` получаем остаток 7 и расход 8. Вывод работает для поддержанных форм уравнений. Произвольное нелинейное ограничение может потребовать другой записи или оказаться вне профиля.

Порядок `require` определяет, какие данные вернёт `REVERT` при достаточном газе. Для `spend(11)` с остатком 5 сработает `Insufficient(msg.sender, 5, 11)`, с остатком 12 сработает `AboveLimit(11)`. Если убрать проверку остатка, встроенная проверка `-=` всё равно запретит перерасход, но при срабатывании вернёт пустые данные. Дополнительные проверяемые свойства можно вынести в [SpendingLimit.rules](../examples/fixed/SpendingLimit.rules).

## Адреса, таблицы и события

В [Token.lean](../examples/fixed/Token.lean) баланс задаётся полем `Nat[address]`, разрешение на расходование задаётся полем `Nat[address, address]`. Конструктор выдаёт начальную сумму создателю через `singleBalance msg.sender initial`. Остальные балансы и разрешения нулевые. Инвариант `sumsTo s.balances s.supply` связывает сумму балансов с выпуском.

```lean
  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { balances[owner] -= n, balances[dst] += n, limits[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)
```

`msg.sender` — непосредственный вызывающий в данном кадре. Вложенный вызов получает своего отправителя. В прямом `transfer` отправитель определяет счёт списания, в `transferFrom` он расходует разрешение владельца. При `owner = dst` требуется достаточный баланс, а итоговый баланс сохраняется. Конечное разрешение уменьшается, `unless max` оставляет без изменения разрешение `2^256 - 1`. В этой форме `: bool` успешный переход возвращает `true`. Объявление `event Transfer(indexed address, indexed address, uint256)` задаёт темы и данные для `emit`.

Для таблицы разрешений проверьте условие `LP.Separate` на используемых парах ключей. Оно требует разных слотов у разных пар. Область ключей, проверенную для конкретной истории, нельзя автоматически распространить на любые будущие обращения.

## Внешний вызов и доверие

[Collection.lean](../examples/fixed/Collection.lean) читает баланс коллектора и запрашивает перевод со счёта вызывающего. Адрес токена приходит в конструктор.

```lean
import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

contract Collection (s, msg) {
  state token, last : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
  external collect(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
}
```

`readFrom` выполняет статическое чтение. `msg.self` обозначает адрес коллектора. `requireTrue` требует положительный ответ на `transferFrom` перед обновлением `last`. В токене отправителем этого вызова будет коллектор, поэтому разрешение должно быть выдано ему.

Различайте три основания для вывода о внешнем контракте.

1. **Интерфейс** определяет форму запроса и проверяемый ответ. Произвольный токен может вернуть `true` без перевода средств.
2. **Предположение** позволяет опереться на явно заданное свойство успешного ответа `view` длиной в одно слово. См. [Assumed.lean](../Hence/DSL/Fixed/Assumed.lean). Вывод зависит от истинности предположения.
3. **Проверенный код** можно связать с вызывающим через `link-roles --peer` или проект. В [Pool.json](../examples/fixed/Pool.json) указаны клиент [SharePool](../examples/fixed/SharePool.lean) и провайдеры. Проверьте привязку адресов к коду, область запросов и условия истории в отчёте. Опция `--token` использует специальную модель `Token.code` и отличается от привязки пакета `Token.lean` через `--peer`.

В профилях Fixed с блокировкой повторный вход во время защищённого участка отклоняется, в том числе для `view`. Оптимизация `--direct-entry` предназначена для проверенных локальных методов без внешних обращений. Успех проверки интерфейса сам по себе не даёт гарантии безопасности произвольного callback или флеш-займа.

В [режиме CEI](reentrancy.md) для подходящих `requireTrue` компилятор публикует состояние из `update` до вызова. Адресат может прочитать его и выполнить вложенный переход. Применяйте режим, если этот порядок соответствует протоколу. В случае отказа восстанавливается журнал входа. Для явно ограниченной фазы, в которой нужен доступ только к одному методу, см. [обработчик возврата займа](flash-policy.md).

## Текстовый DSL Auto

Тот же счётчик в [Count.hence](../examples/auto/Count.hence) обходится без импорта Lean. В этом синтаксисе `external view` объявляет чтение, поля доступны по имени, тип `uint256` задаёт диапазон.

```text
contract Count {
  state total: uint256

  external view count() = total
  external increase(n: Nat) { total += n }
}
```

```sh
python3 scripts/hence.py build examples/auto/Count.hence .work/CountAuto --engine auto
python3 scripts/hence.py verify examples/auto/Count.hence .work/CountAuto --engine auto
```

В [FixedUnits.hence](../examples/auto/FixedUnits.hence) запись `entity Wallet(owner: address) { units: Nat }` задаёт семейство счетов. Выражение `Wallet(msg.sender)` выбирает счёт, а параметр `to: Wallet` кодируется в ABI адресом. Инвариант `sum(Wallet.units)` позволяет вывести `to.units = ?` после списания. Профиль `auto` проверяет локальные операции. Для вызовов по интерфейсу используйте соответствующий профиль из справочника CLI.

## DSL.Service и обменник

В [Exchange.hence](../examples/historical/Exchange.hence) описаны связи с другими контрактами и расчёт цены. Пул наследует доли из [LiquidityToken.hence](../examples/historical/LiquidityToken.hence). В [ExchangeActions.hence](../examples/historical/ExchangeActions.hence) внутренний `transition` используют и при получении ETH, и при вызове метода ABI.

```text
  transition ethInput(minTokens: Nat, deadline: Nat, recipient: address) {
    require deadline >= block.timestamp && msg.value > 0 && minTokens > 0
    let reserve: Nat = call token.balanceOf(self)
    let eth = self.balance - msg.value
    let tokens = inputPrice(eth, reserve, msg.value)
    require tokens >= minTokens
    require call token.transfer(recipient, tokens)
    emit TokenPurchase(msg.sender, msg.value, tokens)
    return tokens
  }

  receive() {
    ethInput(1, block.timestamp, msg.sender)
  }
  external payable ethToTokenSwapInput(minTokens: Nat, deadline: Nat) =
    ethInput(minTokens, deadline, msg.sender)
```

`self.balance` при входе уже учитывает платёж. Вычитая `msg.value`, получаем резерв до этого платежа. `call` задаёт запрос к связанному контракту, `require call` проверяет положительный ответ. `receive()` принимает пустые входные данные, `payable` разрешает передавать ETH методу. В соседнем `ethOutput` операция `send` возвращает сдачу.

```sh
python3 scripts/hence.py build examples/historical .work/MarketSlices --engine market-slices --trust native
python3 scripts/hence.py verify examples/historical .work/MarketSlices --engine market-slices --trust native
```

`market-slices` поддерживает изменения в пределах распознаваемых схем Exchange. Проверка **частичная**. [Правило для конечных историй](../Hence/Market/Universal.lean) требует условий на установленный код, исходное состояние, участников и средства. Соответствие хранилища модели зависит от разделения затронутых ключей. Условия перечислены в `coverage.networks`. Опция `--replay` проверяет конкретную историю. Её успешное прохождение не доказывает свойства всех возможных сетей. Для [ThreePool](../examples/historical/ThreePool.md) действуют отдельные модели и условия.
